# Polygonal interpolation through the original thrackle crossings

For the smooth drawings in the frozen target, mark the endpoints and all meeting parameters on each edge. These are finite sets. Choose arbitrarily fine partitions containing every mark and interpolate each curve by chords. The resulting curves keep every original meeting at its original two parameters. The following estimates ensure that sufficiently fine choices create no new meetings.

If the derivative of a curve on an interval differs by at most $\kappa$ from a vector $v$, the mean-value inequality makes the error $f(t)-tv$ $\kappa$-Lipschitz on that interval. On each mesh cell, chord interpolation of that error is exactly the chord interpolant of $f$ minus $tv$. It has the same Lipschitz bound, since its slope is the original error secant between the two endpoints. The triangle inequality adds the bounds on consecutive cells, with the lengths adding to the total parameter difference. Choose the mesh size smaller than the distance from a smaller test interval to the boundary of the derivative neighborhood, wherever that boundary lies inside $[0,1]$. Then all cells meeting the test interval lie inside the derivative neighborhood. Lean verifies the chord and mesh bounds.

For a pair of distinct edges meeting at parameters $(s,t)$, write $L(u,v)=u f'(s)-v g'(t)$. It is invertible by transversality, so $\|Lw\|\ge\lambda\|w\|$ for some $\lambda>0$. On a smaller rectangle around $(s,t)$ inside the parameter square, choose the curve error bounds with $2\kappa<\lambda$ in the product sup norm. The difference of the two interpolants, after subtracting $L$, is $2\kappa$-Lipschitz on this rectangle. A second zero there would contradict the lower bound for $L$. One-sided parameter intervals suffice for a shared endpoint. Outside the relative interior of the rectangle, the original difference avoids zero on a compact set. Its distance from zero has a positive minimum, so uniform approximation excludes meetings there. Uniform approximation follows from uniform continuity because the interpolant is a convex combination of endpoint values on each cell.

For each individual edge, the derivative has a positive minimum norm on $[0,1]$. By uniform continuity of the derivative, a short parameter interval and all sufficiently fine cells meeting it have small derivative error relative to the derivative at its first parameter. The same secant estimate makes the interpolant injective on each such interval. Parameter pairs at least the chosen interval length apart form a compact set on which the original curve has no self-meeting, so uniform approximation also excludes those self-meetings. Nonincident vertices have positive distance from the compact original arcs. Every condition involves only finitely many curves and pairs, so a common mesh-size bound suffices.

At a marked point, the incoming and outgoing chord directions lie in arbitrarily small cones about the corresponding original rays. Transversality separates these rays for distinct edges, so the cyclic order is preserved. Thus the two strands at an interior meeting alternate. Filković’s local surgery replaces the polygonal strands inside a small disk by chords with the same alternating boundary endpoints. The endpoints may be perturbed within their prescribed order to avoid concurrence at interior crossings. This gives the required general position. The surgery and the reduction from drawing to graph conditions are outside the Lean lemmas here. [Filković, §2.1](https://arxiv.org/html/2612.01414v1#S2.SS1) · [Prior crossing stability proof](https://github.com/lean4human/L4H-20261217-082230-1777-BipartitePlaneThrackleFiveQuartersBound/issues/3#issuecomment-7831503057)

Compile the frozen `lean/targets/proposition/Target.lean` as `Target.olean` on the Lean search path. Lean 4.35.0 checked `PolygonalSecants.lean` at trust level zero with warnings treated as errors using Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Developed in Codex with GPT-6 and shared under CC BY 4.0. [Frozen target](https://github.com/lean4human/L4H-20261217-082230-1777-BipartitePlaneThrackleFiveQuartersBound/blob/763d38672f695824a80453490bc5e5768b78999a/lean/targets/proposition/Target.lean)

## A common mesh that retains marked parameters

Lean checks that any finite set of parameters in the unit interval can
be adjoined to a uniform grid to make a common mesh. Given any positive
width bound, choose a denominator whose reciprocal is smaller than
that bound. If two mesh nodes are consecutive, the first grid node
strictly above the left node is at or beyond the right node. This
bounds the width of the gap by one grid step.

For a family of curves, copy the original values at each mesh node.
Between consecutive nodes, use the chord between the nearest mesh
points on either side. The affine formula agrees with both endpoint
values, so a single function has the required restriction on every
closed cell. In a finite drawing the marks can include both parameters
at every edge meeting. They then retain the original equality at
every marked meeting.

The passage from these interpolants and secant bounds to all the
drawing and surgery requirements remains open here. Compile the frozen
Target.lean first and run the check below in the pinned environment.

~~~sh
lean --trust=0 -DwarningAsError=true MarkedMesh.lean
~~~

The axiom audit lists propext, Classical.choice and Quot.sound. The
mesh proof and explanation are available under CC BY 4.0.
