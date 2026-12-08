-- Prove2me | Definitions.hex_7e.hex_fe.Def_StabPolytopeMagic_ConvexGeometry
-- name    : StabPolytopeMagic_ConvexGeometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:15.031282+00:00
-- url     : https://prove2.me/theorems/7efe9216-8a6b-5a96-a715-5adf91d7936b
-- title:
--   Inradius, polar body, volume radius and facets of a subset of $\mathbb R^m$
-- statement:
--   Let $V=\mathbb R^\iota$ ($\iota$ finite, $m=|\iota|$) with its Euclidean inner product, norm and Lebesgue measure, and let $K\subseteq V$.
--
--   - **Inradius:** $r_{\mathrm{in}}(K)=\sup\{r\ge0:\ \overline B(z,r)\subseteq K \text{ for some } z\in V\}$, the radius of the largest closed Euclidean ball (any centre) contained in $K$.
--   - **Polar:** $K^\circ=\{Y\in V:\ \langle X,Y\rangle\le 1\ \text{for all } X\in K\}$.
--   - **Volume radius** (Eq. (2)): $\mathrm{vrad}(K)=\big(\mathrm{Vol}(K)/\mathrm{Vol}(B_2^m)\big)^{1/m}$, with $B_2^m$ the Euclidean unit ball.
--   - **Gauge:** $\|X\|_K=\inf\{t>0: X\in tK\}$ (Mathlib's `gauge`).
--   - **Facet:** a nonempty exposed face $F$ of $K$ (the set of maximizers over $K$ of a linear functional) whose affine span has dimension $m-1$. The **facet count** is the number of facets.
--
--   **Formalization Note** The supremum defining the inradius is a real `sSup`; for a bounded nonempty $K$ it is a genuine supremum (the set contains $0$ and is bounded by the diameter). The volume radius uses `(volume K).toReal`, finite for bounded $K$. The facet dimension is compared as $\dim F+1=m$ in $\mathbb N$, without subtraction, and a facet must be nonempty. `facetCount` is `Set.ncard`, finite for a polytope.
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Sec. II, Eqs. (1)-(2), p. 2 (inradius, volume radius, polar, gauge); Sec. VI, pp. 4-5 and App. F, p. 10 (facets)

import Mathlib

/-!
Convex-geometry notions used by Z. Liu and Z.-W. Liu, *On the geometry, typicality, and
detectability of quantum magic* (arXiv:2609.03944v3), Sec. II, p. 2 (Eqs. (1)-(2), polar, gauge)
and Sec. VI / App. F, pp. 4-5, 10-11 (facets).

Everything lives in a real Euclidean space `EuclideanSpace ℝ ι` (`ι` finite), with its standard
inner product, norm and Lebesgue measure `volume`. The paper's ambient space, the
`(d² − 1)`-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner
product, is identified with such a space by an isometry in `Def_StabPolytopeMagic_StabilizerPolytope`.
The gauge `‖X‖_K = inf {t > 0 : X ∈ tK}` is Mathlib's `gauge K X`.
-/

namespace StabPolytopeMagic

open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- Inradius (p. 2): the supremum of the radii `r ≥ 0` of the closed Euclidean balls (any centre)
contained in `K`. For a bounded nonempty `K` the set is nonempty (it contains `0`) and bounded,
so the supremum is a genuine supremum. -/
noncomputable def inradius (K : Set (EuclideanSpace ℝ ι)) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ z : EuclideanSpace ℝ ι, Metric.closedBall z r ⊆ K}

/-- Polar body (p. 2): `K° = {Y : ⟨X, Y⟩ ≤ 1 for every X ∈ K}` (one-sided, as in the paper). -/
def polar (K : Set (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι) :=
  {y | ∀ x ∈ K, inner ℝ x y ≤ 1}

/-- Volume radius, Eq. (2), p. 2: `vrad(K) = (Vol(K) / Vol(B₂^m))^{1/m}` with `m = card ι` the
dimension and `B₂^m` the Euclidean unit ball; `Vol` is the Lebesgue measure. -/
noncomputable def vrad (K : Set (EuclideanSpace ℝ ι)) : ℝ :=
  ((volume K).toReal / (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal) ^
    (1 / (Fintype.card ι : ℝ))

/-- A facet of the convex set `K` (pp. 4-5): a nonempty exposed face of `K` whose affine span has
dimension one less than the ambient dimension `card ι`. (The dimension is compared in `ℕ`
without subtraction: `dim F + 1 = m`.) -/
def IsFacet (K F : Set (EuclideanSpace ℝ ι)) : Prop :=
  F.Nonempty ∧ IsExposed ℝ K F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card ι

/-- The number of facets of `K` (`Set.ncard`; finite for a polytope). -/
noncomputable def facetCount (K : Set (EuclideanSpace ℝ ι)) : ℕ :=
  Set.ncard {F : Set (EuclideanSpace ℝ ι) | IsFacet K F}

end StabPolytopeMagic


