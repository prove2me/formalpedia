-- Prove2me | Definitions.hex_b3.hex_17.Def_StochOptCoupling_MPSOrbit
-- name    : StochOptCoupling_MPSOrbit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:42.18259+00:00
-- url     : https://prove2.me/theorems/b3175566-4833-52ed-a3ce-fa4f8a8536d5
-- title:
--   Section 3.2: the concave order on a compact convex X ⊆ ℝⁿ, MPS(µ), concavification, affine envelope regions, strict contact, barycentric splitting
-- statement:
--   Let $X=K\subseteq\mathbb R^n$ be compact and convex.
--
--   - The **concave test cone** consists of the bounded upper semicontinuous functions on $K$ that are concave on $K$. Write $\operatorname{MPS}(\mu)=\{\nu:\nu\preceq_{\text{concave}}\mu\}$.
--   - For $f:K\to\mathbb R$, the **concavification** $\bar f$ is the $C$-envelope for this cone. Both $f$ and $\bar f$ are extended by $0$ off $K$.
--   - $S=\{x\in K:\bar f(x)=f(x)\}$, and $\mathcal A$ is the set of interior points of $K$ where $\bar f$ is differentiable.
--   - For $x\in\mathcal A$, the supporting hyperplane is $h^x(y)=\bar f(x)+\langle\nabla\bar f(x),y-x\rangle$. Then $R_{h^x}=\{y\in K:\bar f(y)=h^x(y)\}$ and $T_{h^x}=\{y\in K:f(y)=h^x(y)\}$.
--   - $f$ has a **strict contact** if, for Lebesgue-a.e. $x\in S\cap\mathcal A$, $x\notin\operatorname{conv}(T_{h^x}\setminus\{x\})$.
--   - At $x$, the affine envelope region is **simplicial-touching**, and $\eta$ is the **unique barycentric splitting** of $x$, if: $x\in\mathcal A$; $R_{h^x}$ is the convex hull of an affinely independent finite set $V$ with $V=T_{h^x}$ (so $\operatorname{ext}(R_{h^x})=T_{h^x}$); and $\eta=\sum_{v\in V}w_v\delta_v$ with $w\ge0$, $\sum_v w_v=1$ and $\sum_v w_vv=x$.
--
--   **Formalization Note.** The paper writes "C is the set of concave functions on $\mathbb R^n$". On $X$ we use the bounded upper semicontinuous concave functions, the class that meets the standing assumptions of Section 2. The weights $w$ are unique because $V$ is affinely independent.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 3.2, Multidimensional MPS, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone

open MeasureTheory

namespace StochOptCoupling

variable {n : ℕ}

/-- The test cone of the concave order on `X = K ⊆ ℝⁿ` (Section 3.2, p. 19): the bounded upper
semicontinuous functions on `K` that are concave on `K` (concavity is checked on the extension of
`g` by `0` off `K`, whose values off `K` play no role in `ConcaveOn ℝ K`). -/
def concaveCone (K : Set (EuclideanSpace ℝ (Fin n))) : Set (K → ℝ) :=
  {g | IsBddUSC g ∧ ConcaveOn ℝ K (Function.extend (Subtype.val : K → EuclideanSpace ℝ (Fin n)) g 0)}

/-- `MPS(μ) = {ν : ν ⪯_concave μ}` (p. 19). -/
def MPS (K : Set (EuclideanSpace ℝ (Fin n))) (μ : ProbabilityMeasure K) : Set (ProbabilityMeasure K) :=
  orbit (concaveCone K) μ

/-- The function `f : K → ℝ`, extended by `0` to `ℝⁿ`. -/
noncomputable def extOn (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Function.extend (Subtype.val : K → EuclideanSpace ℝ (Fin n)) f 0

/-- The concavification `f̄` (the `C`-envelope for the concave cone), extended by `0` to `ℝⁿ`. -/
noncomputable def concavification (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  extOn K (envelope (concaveCone K) f)

/-- `S = {x : f̄(x) = f(x)}` (p. 19), as a subset of `K ⊆ ℝⁿ`. -/
def mpsContactSet (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ K ∧ concavification K f x = extOn K f x}

/-- `𝒜`, the differentiability points of `f̄` (interior points of `K` at which `f̄` is
differentiable). -/
def mpsDiffSet (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ interior K ∧ DifferentiableAt ℝ (concavification K f) x}

/-- The supporting hyperplane `h^x(y) = f̄(x) + ⟨∇f̄(x), y - x⟩` of `f̄` at `x ∈ 𝒜`. -/
noncomputable def supportHyperplane (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => concavification K f x + inner ℝ (gradient (concavification K f) x) (y - x)

/-- `R_{h^x} = {y ∈ K : f̄(y) = h^x(y)}` (p. 19). -/
def affineRegion (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | y ∈ K ∧ concavification K f y = supportHyperplane K f x y}

/-- `T_{h^x} = {y ∈ K : f(y) = h^x(y)}` (p. 19). -/
def touchingSet (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | y ∈ K ∧ extOn K f y = supportHyperplane K f x y}

/-- Strict contact (p. 19): for Lebesgue-a.e. `x ∈ S ∩ 𝒜`, `x ∉ conv(T_{h^x} \ {x})`. -/
def HasStrictContact (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ mpsContactSet K f → x ∈ mpsDiffSet K f →
    x ∉ convexHull ℝ (touchingSet K f x \ {x})

/-- At the point `x`, the affine envelope region `S^c_{h^x}` is simplicial-touching (`x ∈ 𝒜`,
`R_{h^x}` is a simplex, i.e. the convex hull of an affinely independent finite set `V`, and
`ext(R_{h^x}) = V = T_{h^x}`), and the measure `η` on `ℝⁿ` is the unique barycentric splitting of
`x` (p. 19): `η = ∑_{v ∈ V} w_v δ_v` with `w ≥ 0`, `∑ w_v = 1`, `∑ w_v v = x`. -/
def IsSimplicialSplitting (K : Set (EuclideanSpace ℝ (Fin n))) (f : K → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (η : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  x ∈ mpsDiffSet K f ∧
    ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      AffineIndependent ℝ ((↑) : V → EuclideanSpace ℝ (Fin n)) ∧
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) = affineRegion K f x ∧
      (V : Set (EuclideanSpace ℝ (Fin n))) = touchingSet K f x ∧
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧
        ∑ v ∈ V, w v • v = x ∧ η = ∑ v ∈ V, ENNReal.ofReal (w v) • Measure.dirac v

end StochOptCoupling


