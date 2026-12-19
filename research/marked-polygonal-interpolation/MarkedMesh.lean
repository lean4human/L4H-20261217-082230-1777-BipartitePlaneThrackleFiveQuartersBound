import Target
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

open Set

namespace ThrackleInterpolation

/-- Adjoining the marked parameters to a sufficiently fine uniform grid
gives arbitrarily short gaps between consecutive mesh nodes. -/
theorem exists_marked_mesh (marks : Finset ℝ)
    (within : ∀ z ∈ marks, z ∈ Icc (0 : ℝ) 1) {δ : ℝ} (positive : 0 < δ) :
    ∃ M : Finset ℝ, marks ⊆ M ∧ 0 ∈ M ∧ 1 ∈ M ∧
      (∀ z ∈ M, z ∈ Icc (0 : ℝ) 1) ∧
      ∀ a ∈ M, ∀ b ∈ M, a < b →
        (∀ z ∈ M, a < z → z < b → False) → b - a < δ := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (1 / δ))
  have kpos : (0 : ℝ) < k := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hk)
  have width : 1 / (k : ℝ) < δ := by
    apply (div_lt_iff₀ kpos).mpr
    have h := (div_lt_iff₀ positive).mp ((le_max_right (1 : ℝ) (1 / δ)).trans_lt hk)
    simpa only [mul_comm] using h
  let grid := (Finset.range (k + 1)).image (fun i : ℕ => (i : ℝ) / (k : ℝ))
  let M := marks ∪ grid
  have gridPoint (i : ℕ) (hi : i ≤ k) : (i : ℝ) / (k : ℝ) ∈ M := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have h0 : (0 : ℝ) ∈ M := by simpa using gridPoint 0 (Nat.zero_le k)
  have h1 : (1 : ℝ) ∈ M := by simpa [kpos.ne'] using gridPoint k le_rfl
  have bounds (z : ℝ) (hz : z ∈ M) : z ∈ Icc (0 : ℝ) 1 := by
    rcases Finset.mem_union.mp hz with h | h
    · exact within z h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      constructor
      · positivity
      · rw [div_le_iff₀ kpos, one_mul]
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine ⟨M, Finset.subset_union_left, h0, h1, bounds, ?_⟩
  intro a ha b hb order consecutive
  let i := ⌊a * (k : ℝ)⌋₊ + 1
  have aSmall : a < 1 := order.trans_le (bounds b hb).2
  have aNonnegative : 0 ≤ a * (k : ℝ) := mul_nonneg (bounds a ha).1 kpos.le
  have floorBound := Nat.floor_le aNonnegative
  have hi : i ≤ k := by
    have product : a * (k : ℝ) < k := by nlinarith only [aSmall, kpos]
    have intBound : ⌊a * (k : ℝ)⌋₊ < k := by
      exact_mod_cast floorBound.trans_lt product
    exact Nat.succ_le_of_lt intBound
  let z : ℝ := (i : ℝ) / k
  have zmem : z ∈ M := gridPoint i hi
  have az : a < z := by
    apply (lt_div_iff₀ kpos).mpr
    dsimp [i]
    exact_mod_cast Nat.lt_floor_add_one (a * (k : ℝ))
  have bz : b ≤ z := le_of_not_gt (fun h => consecutive z zmem az h)
  have zUpper : z ≤ a + 1 / (k : ℝ) := by
    apply (div_le_iff₀ kpos).mpr
    dsimp [i]
    push_cast
    rw [add_mul, div_mul_cancel₀ _ kpos.ne']
    linarith
  linarith

noncomputable def meshChord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (a b t : ℝ) : E :=
  f a + ((t - a) / (b - a)) • (f b - f a)

private theorem chord_at_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (a b : ℝ) : meshChord f a b a = f a := by simp [meshChord]

private theorem chord_at_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) {a b : ℝ} (strict : a < b) :
    meshChord f a b b = f b := by
  simp [meshChord, sub_ne_zero.mpr strict.ne']

/-- A finite mesh containing both endpoints admits a single interpolant
that matches every marked value and is affine on each closed mesh cell. -/
theorem exists_interpolant_on_mesh {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (M : Finset ℝ) (h0 : 0 ∈ M) (h1 : 1 ∈ M)
    (within : ∀ z ∈ M, z ∈ Icc (0 : ℝ) 1) :
    ∃ g : ℝ → E, (∀ z ∈ M, g z = f z) ∧
      ∀ a ∈ M, ∀ b ∈ M, a < b →
        (∀ z ∈ M, a < z → z < b → False) →
        ∀ t ∈ Icc a b, g t = meshChord f a b t := by
  classical
  let L (t : ℝ) := M.filter (· ≤ t)
  let R (t : ℝ) := M.filter (t ≤ ·)
  have lNonempty (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (L t).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨h0, ht.1⟩⟩
  have rNonempty (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (R t).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨h1, ht.2⟩⟩
  let g (t : ℝ) := if t ∈ M then f t else
    if ht : t ∈ Icc (0 : ℝ) 1 then
      meshChord f ((L t).max' (lNonempty t ht)) ((R t).min' (rNonempty t ht)) t
    else f t
  refine ⟨g, fun z hz => by simp [g, hz], ?_⟩
  intro a ha b hb ab adjacent t ht
  rcases eq_or_lt_of_le ht.1 with h | haLt
  · subst t
    simp [g, ha, chord_at_left]
  rcases eq_or_lt_of_le ht.2 with h | tb
  · subst t
    simp [g, hb, chord_at_right f ab]
  have outside : t ∉ M := fun hm => adjacent t hm haLt tb
  have interval : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(within a ha).1.trans ht.1, ht.2.trans (within b hb).2⟩
  have lMax : (L t).max' (lNonempty t interval) = a := by
    apply le_antisymm
    · apply Finset.max'_le
      intro z hz
      obtain ⟨zm, zt⟩ := Finset.mem_filter.mp hz
      by_contra! az
      exact adjacent z zm az (zt.trans_lt tb)
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha, ht.1⟩)
  have rMin : (R t).min' (rNonempty t interval) = b := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb, ht.2⟩)
    · apply Finset.le_min'
      intro z hz
      obtain ⟨zm, tz⟩ := Finset.mem_filter.mp hz
      by_contra! zb
      exact adjacent z zm (haLt.trans_le tz) zb
  simp only [g, ite_eq_right outside, dite_eq_left interval, lMax, rMin]


/-- A single arbitrarily fine partition suffices for a whole family of curves.
The mark set can contain both parameters of every specified meeting. -/
theorem exists_simultaneous_marked_interpolants {ι E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ι → ℝ → E) (marks : Finset ℝ)
    (within : ∀ z ∈ marks, z ∈ Icc (0 : ℝ) 1) {δ : ℝ} (positive : 0 < δ) :
    ∃ (M : Finset ℝ) (g : ι → ℝ → E), marks ⊆ M ∧ 0 ∈ M ∧ 1 ∈ M ∧
      (∀ z ∈ M, z ∈ Icc (0 : ℝ) 1) ∧
      (∀ i z, z ∈ M → g i z = f i z) ∧
      ∀ a ∈ M, ∀ b ∈ M, a < b →
        (∀ z ∈ M, a < z → z < b → False) →
        b - a < δ ∧ ∀ i t, t ∈ Icc a b → g i t = meshChord (f i) a b t := by
  obtain ⟨M, contains, zero, one, bounds, gaps⟩ := exists_marked_mesh marks within positive
  choose g nodes cells using fun i => exists_interpolant_on_mesh (f i) M zero one bounds
  exact ⟨M, g, contains, zero, one, bounds, nodes,
    fun a ha b hb strict adjacent => ⟨gaps a ha b hb strict adjacent,
      fun i => cells i a ha b hb strict adjacent⟩⟩

end ThrackleInterpolation

#print axioms ThrackleInterpolation.exists_marked_mesh
#print axioms ThrackleInterpolation.exists_interpolant_on_mesh
#print axioms ThrackleInterpolation.exists_simultaneous_marked_interpolants
