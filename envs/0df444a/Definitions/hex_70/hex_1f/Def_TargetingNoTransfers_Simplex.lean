-- Prove2me | Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
-- name    : TargetingNoTransfers_Simplex
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:32:09.575707+00:00
-- url     : https://prove2.me/theorems/701f959c-61fe-563d-b5fd-dee8abcf3f0f
-- title:
--   The type simplex $\Gamma$, the hyperplane $H$, normalized Hausdorff measures and intrinsic calculus
-- statement:
--   Points of $\mathbb R^N$ are taken in Euclidean space, goods are indexed by $\{1,\dots,N\}$ and $\theta\cdot z=\sum_i\theta_iz_i$.
--
--   1. **Simplex** $\Gamma=\{\theta\in\mathbb R^N_+:\sum_i\theta_i=1\}$, its relative interior $\Gamma^\circ$ (all $\theta_i>0$) and relative boundary $\partial\Gamma$ (some $\theta_i=0$); the hyperplane $H=\{\sum_i\theta_i=1\}$ and its tangent space $TH=\{v:\sum_iv_i=0\}$.
--   2. **Measures.** The normalized $d$-dimensional Hausdorff measure $\mathcal H^d=\frac{\omega_d}{2^d}\,\mu_H^d$, where $\mu_H^d$ is built from covers weighted by $\operatorname{diam}^d$ and $\omega_d$ is the volume of the Euclidean unit ball of $\mathbb R^d$; $m=\mathcal H^{N-1}$ (the reference measure $d\theta$ on $\Gamma$) and $\sigma=\mathcal H^{N-2}$.
--   3. **Intrinsic gradient** (Definition 13): $w=\nabla_H\eta(\theta)$ if $w\in TH$ and the directional derivative of $\eta$ at $\theta$ along every $v\in TH$ exists and equals $w\cdot v$ (set to $0$ where it does not exist).
--   4. **Divergence in $H$** of a differentiable field $X$: $\operatorname{div}_HX(\theta)=\sum_i\big(DX(\theta)(e_i-\tfrac1N\mathbf 1)\big)_i$, the trace of $DX(\theta)$ on $TH$.
--   5. **Outward unit conormal** of $\{\langle a,\theta\rangle\ge0\}$ in $H$: $-Pa/\|Pa\|$ with $P$ the orthogonal projection onto $TH$; on the face $\{\theta_k=0\}$ of $\partial\Gamma$ this is $\nu=-P e_k/\|Pe_k\|$.
--   6. **Faces** $\Gamma_B=\{\theta\in\Gamma:\theta_i=0\ \forall i\notin B\}$, their relative interiors, affine hulls and tangent spaces, and $\Theta_B=(\theta_i)_{i\in B}/\sum_{i\in B}\theta_i$ (Assumption 2); coordinate permutations $\theta\mapsto(\theta_{\sigma(i)})_i$.
--
--   **Formalization Note** With this normalization $\mathcal H^d$ is $d$-dimensional surface measure, so the divergence theorem (Theorem 5) holds for $m$ and $\sigma$ as written. Theorems assume $N\ge2$, so the dimensions $N-1$, $N-2$ are the paper's. The conormal formula at the lower-dimensional corners of $\partial\Gamma$ is immaterial ($\sigma$-null).
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Section 5, Appendix B.2, Definition 13, Definition 8, pp. 9, 20, 43–44

import Mathlib

open MeasureTheory
open scoped ContDiff

namespace TargetingNoTransfers

/-!
# The type simplex, its hyperplane, surface measures and intrinsic calculus

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: the simplex `Γ` (Section 5,
p. 9), the hyperplane `H`, its tangent space `TH` and the intrinsic gradient (Appendix B.2,
Definition 13, pp. 43–44), the divergence and outward unit conormal used in Theorem 5 and in
the rent measure (4) (p. 16, p. 44), and the measures `m` and `σ` (Definition 8, p. 20).

**Formalization Note.**
* Points of `ℝ^N` (types, values and allocations alike) are `Pt N = EuclideanSpace ℝ (Fin N)`,
  so that the Hausdorff measures below are taken for the Euclidean metric. Goods are `Fin N`
  (the paper's good `i ∈ {1,…,N}` is `i - 1`). `dot θ z = ∑ i, θ i * z i`.
* `hausdorffNorm N d` is the normalized `d`-dimensional Hausdorff measure on `ℝ^N`:
  Mathlib's `μH[d]` (covers weighted by `diam^d`) multiplied by `ω_d / 2^d`, `ω_d` the volume of
  the Euclidean unit ball of `ℝ^d`. This is the standard normalization (Federer; Evans–Gariepy)
  under which `d`-dimensional Hausdorff measure is `d`-dimensional surface (Lebesgue) measure,
  so that the divergence theorem (Theorem 5) holds with `volH` and `surf` as written.
* `volH N` is the paper's `m` (`dθ`, `(N−1)`-dimensional Lebesgue measure on `Γ`) and
  `surf N` its `σ` (`(N−2)`-dimensional Hausdorff measure). Every theorem assumes `2 ≤ N`, so
  the natural-number subtractions `N - 1`, `N - 2` are the paper's dimensions.
* `IsIntrinsicGrad η θ w` is Definition 13: `w ∈ TH` and the directional derivative of `η` at
  `θ` along every `v ∈ TH` exists and equals `w · v`. `gradH η θ` is that vector when it exists
  and `0` otherwise (the paper only uses it where it exists).
* `divH X θ` is the divergence within `H` of a differentiable field `X : ℝ^N → ℝ^N`: the trace
  of `DX(θ)` restricted to `TH`, i.e. `∑ i (DX(θ)(e_i − 𝟙/N))_i`.
* `conormalOf a` is the outward unit conormal (in `H`) of the region `{⟪a,θ⟫ ≥ 0}` along its
  boundary `{⟪a,θ⟫ = 0}`: `−P a / ‖P a‖`, `P` the orthogonal projection onto `TH`.
  `outerConormal θ` is the outward unit conormal of `∂Γ` at `θ`: on the relative interior of
  the face `{θ_k = 0}` it is `conormalOf e_k`; at the `σ`-null lower-dimensional corners the
  formula gives some vector, which does not affect any `σ`-integral.
* `face B` and `faceTangent B` are the face `Γ_B = {θ ∈ Γ : θ_i = 0 for i ∉ B}` and its tangent
  space, used for Assumption 2 (p. 25); `Γ = face univ`.
-/

/-- Points of `ℝ^N` with the Euclidean metric. -/
abbrev Pt (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The point of `ℝ^N` with coordinates `f`. -/
def mk {N : ℕ} (f : Fin N → ℝ) : Pt N := WithLp.toLp 2 f

/-- The dot product `θ · z = ∑ i, θ_i z_i`. -/
def dot {N : ℕ} (θ z : Pt N) : ℝ := ∑ i, θ i * z i

/-- The all-ones vector `𝟙`. -/
def ones (N : ℕ) : Pt N := mk (fun _ => 1)

/-- The unit vector `e_i`. -/
def basisVec {N : ℕ} (i : Fin N) : Pt N := mk (fun j => if j = i then 1 else 0)

/-- The type simplex `Γ = {θ ∈ ℝ^N_+ : ∑ θ_i = 1}` (p. 9). -/
def simplex (N : ℕ) : Set (Pt N) := {θ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1}

/-- The hyperplane `H = {θ ∈ ℝ^N : ∑ θ_i = 1}` (p. 43). -/
def hyperplane (N : ℕ) : Set (Pt N) := {θ | ∑ i, θ i = 1}

/-- The tangent space `TH = {v ∈ ℝ^N : ∑ v_i = 0}` (p. 43). -/
def tangentSpace (N : ℕ) : Set (Pt N) := {v | ∑ i, v i = 0}

/-- `TH` as a linear subspace (used for intrinsic derivative norms). -/
def tangentSubspace (N : ℕ) : Submodule ℝ (Pt N) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Finset.sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq] at *
    simp [← Finset.mul_sum, hv]

/-- The relative interior `Γ°` of the simplex. -/
def relInterior (N : ℕ) : Set (Pt N) := {θ | (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1}

/-- The relative boundary `∂Γ` of the simplex. -/
def relBoundary (N : ℕ) : Set (Pt N) := {θ | θ ∈ simplex N ∧ ∃ i, θ i = 0}

/-- The normalized `d`-dimensional Hausdorff measure on `ℝ^N`: `(ω_d / 2^d) · μH[d]`. -/
noncomputable def hausdorffNorm (N d : ℕ) : Measure (Pt N) :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d) • μH[(d : ℝ)]

/-- The paper's `m`: `(N−1)`-dimensional Lebesgue (Hausdorff) measure, the reference measure
`dθ` of densities on `Γ`. -/
noncomputable def volH (N : ℕ) : Measure (Pt N) := hausdorffNorm N (N - 1)

/-- The paper's `σ`: `(N−2)`-dimensional Hausdorff measure. -/
noncomputable def surf (N : ℕ) : Measure (Pt N) := hausdorffNorm N (N - 2)

/-- Definition 13: `w` is the intrinsic gradient `∇_H η(θ)`. -/
def IsIntrinsicGrad {N : ℕ} (η : Pt N → ℝ) (θ w : Pt N) : Prop :=
  w ∈ tangentSpace N ∧
    ∀ v ∈ tangentSpace N, HasDerivAt (fun t : ℝ => η (θ + t • v)) (dot w v) 0

/-- `∇_H η(θ)` where it exists, `0` elsewhere. -/
noncomputable def gradH {N : ℕ} (η : Pt N → ℝ) (θ : Pt N) : Pt N := by
  classical
  exact if h : ∃ w, IsIntrinsicGrad η θ w then h.choose else 0

/-- Orthogonal projection onto `TH`: `P v = v − (∑ v_i / N) 𝟙`. -/
noncomputable def projTH {N : ℕ} (v : Pt N) : Pt N := v - ((∑ i, v i) / N) • ones N

/-- Divergence within `H` of a field `X : ℝ^N → ℝ^N`: `∑ i (DX(θ)(e_i − 𝟙/N))_i`. -/
noncomputable def divH {N : ℕ} (X : Pt N → Pt N) (θ : Pt N) : ℝ :=
  ∑ i, (fderiv ℝ X θ (projTH (basisVec i))) i

/-- Outward unit conormal (in `H`) of `{θ : ⟪a, θ⟫ ≥ 0}` along `{⟪a, θ⟫ = 0}`: `−P a/‖P a‖`. -/
noncomputable def conormalOf {N : ℕ} (a : Pt N) : Pt N := -(‖projTH a‖⁻¹ • projTH a)

/-- Outward unit conormal `ν` of `∂Γ` in `H` at `θ` (on the face `{θ_k = 0}`: `conormalOf e_k`). -/
noncomputable def outerConormal {N : ℕ} (θ : Pt N) : Pt N := by
  classical
  exact conormalOf (∑ k ∈ Finset.univ.filter (fun k => θ k = 0), basisVec k)

/-- The face `Γ_B = {θ ∈ Γ : θ_i = 0 for every i ∉ B}`. -/
def face {N : ℕ} (B : Finset (Fin N)) : Set (Pt N) := {θ | θ ∈ simplex N ∧ ∀ i, i ∉ B → θ i = 0}

/-- Relative interior of the face `Γ_B`. -/
def faceInterior {N : ℕ} (B : Finset (Fin N)) : Set (Pt N) :=
  {θ | θ ∈ face B ∧ ∀ i ∈ B, 0 < θ i}

/-- Affine hull of the face `Γ_B`. -/
def faceHull {N : ℕ} (B : Finset (Fin N)) : Set (Pt N) :=
  {θ | θ ∈ hyperplane N ∧ ∀ i, i ∉ B → θ i = 0}

/-- Tangent space of the face `Γ_B`. -/
def faceTangent {N : ℕ} (B : Finset (Fin N)) : Set (Pt N) :=
  {v | v ∈ tangentSpace N ∧ ∀ i, i ∉ B → v i = 0}

/-- `Θ_B = (θ_i)_{i ∈ B} / ∑_{i ∈ B} θ_i`, as a point of `ℝ^N` vanishing off `B` (p. 25). -/
noncomputable def projFace {N : ℕ} (B : Finset (Fin N)) (θ : Pt N) : Pt N :=
  mk (fun i => if i ∈ B then θ i / ∑ j ∈ B, θ j else 0)

/-- Coordinate permutation `θ ↦ (θ_{σ i})_i` (exchangeability). -/
def permute {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Pt N) : Pt N := mk (fun i => θ (σ i))

end TargetingNoTransfers


