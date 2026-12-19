import Target
import Mathlib.Topology.MetricSpace.Lipschitz

open Set
open scoped NNReal

namespace ThrackleInterpolation

theorem lipschitzOnWith_Icc_glue {E : Type*} [PseudoMetricSpace E]
    {F : ℝ → E} {a b c : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (left : LipschitzOnWith K F (Icc a b)) (right : LipschitzOnWith K F (Icc b c)) :
    LipschitzOnWith K F (Icc a c) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at left right ⊢
  have ordered (x y : ℝ) (hx : x ∈ Icc a c) (hy : y ∈ Icc a c) (hxy : x ≤ y) :
      dist (F x) (F y) ≤ K * dist x y := by
    by_cases hleft : y ≤ b
    · exact left x ⟨hx.1, hxy.trans hleft⟩ y ⟨hy.1, hleft⟩
    by_cases hright : b ≤ x
    · exact right x ⟨hright, hx.2⟩ y ⟨hright.trans hxy, hy.2⟩
    have xle : x ≤ b := le_of_not_ge hright
    have yle : b ≤ y := le_of_not_ge hleft
    calc
      dist (F x) (F y) ≤ dist (F x) (F b) + dist (F b) (F y) := dist_triangle _ _ _
      _ ≤ K * dist x b + K * dist b y :=
        add_le_add (left x ⟨hx.1, xle⟩ b ⟨hab, le_rfl⟩)
          (right b ⟨le_rfl, hbc⟩ y ⟨yle, hy.2⟩)
      _ = K * dist x y := by
        rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr xle), abs_of_nonpos (sub_nonpos.mpr yle),
          abs_of_nonpos (sub_nonpos.mpr hxy)]
        ring
  intro x hx y hy
  rcases le_total x y with h | h
  · exact ordered x y hx hy h
  · simpa only [dist_comm] using ordered y x hy hx h

theorem lipschitzOnWith_of_mesh {E : Type*} [PseudoMetricSpace E]
    {F : ℝ → E} {K : ℝ≥0} (t : ℕ → ℝ) (monotone : Monotone t)
    (n : ℕ) (cell : ∀ i < n, LipschitzOnWith K F (Icc (t i) (t (i + 1)))) :
    LipschitzOnWith K F (Icc (t 0) (t n)) := by
  induction n with
  | zero =>
    rw [Icc_self, lipschitzOnWith_iff_dist_le_mul]
    simp
  | succ n ih =>
    exact lipschitzOnWith_Icc_glue (monotone (Nat.zero_le n)) (monotone (Nat.le_succ n))
      (ih (fun i hi => cell i (Nat.lt_succ_of_lt hi))) (cell n (Nat.lt_succ_self n))

/-- Chord interpolation of a Lipschitz function preserves its Lipschitz bound on the cell. -/
theorem lipschitzOnWith_chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    (hf : LipschitzOnWith K f (Icc a b)) :
    LipschitzOnWith K (fun x => f a + ((x-a)/(b-a)) • (f b - f a)) (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
  have width : 0 < b - a := sub_pos.mpr hab
  have endpointHint := hf b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
  rw [dist_eq_norm, Real.dist_eq, abs_of_pos width] at endpointHint
  intro x _ y _
  have difference :
      (f a + ((x-a)/(b-a)) • (f b - f a)) - (f a + ((y-a)/(b-a)) • (f b - f a)) =
        ((x-y)/(b-a)) • (f b - f a) := by
    calc
      _ = ((x-a)/(b-a)) • (f b - f a) - ((y-a)/(b-a)) • (f b - f a) := by abel
      _ = _ := by
        rw [← sub_smul, show (x-a)/(b-a) - (y-a)/(b-a) = (x-y)/(b-a) by ring]
  rw [dist_eq_norm, difference, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos width,
    Real.dist_eq]
  calc
    _ ≤ (|x - y| / (b - a)) * (K * (b - a)) :=
      mul_le_mul_of_nonneg_left endpointHint (div_nonneg (abs_nonneg _) width.le)
    _ = K * |x - y| := by field_simp

theorem lipschitzOnWith_chord_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {K : ℝ≥0} (v : E) (hab : a < b)
    (hf : LipschitzOnWith K (fun x => f x - x • v) (Icc a b)) :
    LipschitzOnWith K
      (fun x => f a + ((x-a)/(b-a)) • (f b - f a) - x • v) (Icc a b) := by
  have eq (x : ℝ) :
      f a - a • v + ((x-a)/(b-a)) • ((f b - b • v) - (f a - a • v)) =
        f a + ((x-a)/(b-a)) • (f b - f a) - x • v := by
    have scale : ((x-a)/(b-a)) * (b-a) = x-a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    rw [show (f b - b • v) - (f a - a • v) = (f b - f a) - (b-a) • v by
        rw [sub_smul]
        abel,
      smul_sub, smul_smul, scale, sub_smul]
    abel
  have h := lipschitzOnWith_chord hab hf
  convert h using 1
  exact funext (fun x => (eq x).symm)

end ThrackleInterpolation

#print axioms ThrackleInterpolation.lipschitzOnWith_of_mesh
#print axioms ThrackleInterpolation.lipschitzOnWith_chord
#print axioms ThrackleInterpolation.lipschitzOnWith_chord_error
