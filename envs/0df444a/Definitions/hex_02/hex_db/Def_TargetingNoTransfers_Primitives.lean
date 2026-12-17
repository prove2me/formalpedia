-- Prove2me | Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives
-- name    : TargetingNoTransfers_Primitives
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:34:56.52448+00:00
-- url     : https://prove2.me/theorems/02dbd2a6-b27f-5c72-8334-56a28c670af1
-- title:
--   Primitives $(\lambda,g,s)$ and the standing assumptions (Assumption 1, weak gradient and Sobolev trace of $g$)
-- statement:
--   Primitives are $(\lambda,g,s)$ together with two functions carried as data: a weak gradient $\nabla_Hg$ and a trace $\operatorname{tr}g$. The type law is $G=g\cdot m|_\Gamma$.
--
--   The **standing assumptions** are:
--   * $N\ge2$, $s\gg0$;
--   * **Assumption 1**: $\int_\Gamma g\,dm=1$, $g>0$ $m$-a.e. on $\Gamma$, $g\in L^2(m|_\Gamma)$, and $\nabla_Hg\in L^2$ takes values in $TH$ and is the weak gradient of $g$ along $\Gamma$: $\int_\Gamma g\,\partial_v\varphi\,dm=-\int_\Gamma(\nabla_Hg\cdot v)\varphi\,dm$ for every $v\in TH$ and every smooth $\varphi$ vanishing on $H$ outside a compact subset of $\Gamma^\circ$;
--   * **trace**: for every smooth tangent field $X$ and every region $\Omega$ that is $\Gamma$ itself or a pure-option region $\Gamma_i(q)=\{\theta\in\Gamma:q_i\theta_i\ge q_k\theta_k\ \forall k\}$ ($q\in\mathbb R^N_{++}$), Green's identity
--   $$\int_\Omega(\nabla_Hg\cdot X+g\,\operatorname{div}_HX)\,dm=\sum_{\text{faces }F\text{ of }\Omega}\int_F\operatorname{tr}g\,(X\cdot\nu_F)\,d\sigma$$
--   holds, with $\operatorname{tr}g$ $\sigma$-integrable on every face and $\nu_F$ the outward unit conormal;
--   * $\lambda$ is measurable, $0\le\lambda\le C$ on $\Gamma$, and $\lambda>0$ $G$-a.e.
--
--   **Formalization Note** Mathlib has no Sobolev spaces; Assumption 1's weak derivatives and the trace convention of p. 44 are encoded by these identities. For $g\in H^1$ the weak gradient is unique a.e., the trace exists on every such face (two-sided traces agree on interior interfaces, and the quasi-continuous representative of $g$ restricts to all of them), and it is unique $\sigma$-a.e. Abstract $(\lambda,g,s)$ generalize the paper's $F$-derived primitives, which satisfy all of these properties.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Assumption 1 and λ, p. 10; trace convention, p. 44; Theorem 5, p. 44

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex

open MeasureTheory
open scoped ContDiff

namespace TargetingNoTransfers

/-!
# Primitives `(λ, g, s)` and the standing assumptions (Assumption 1)

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: Assumption 1 (p. 10), the weight
`λ` (p. 10), supplies `s` (Section 3, p. 5), and the convention (p. 44) that boundary and
interface integrals of `g` use its Sobolev trace, characterized through the divergence
theorem on `H` (Theorem 5, p. 44).

**Formalization Note.**
* The density `g` of `G` is taken with respect to `m = volH N` restricted to `Γ`:
  `G = (volH N).restrict Γ |>.withDensity g`.
* "first weak derivatives along `Γ` are square-integrable" is `IsWeakGradΓ g grad` with
  `grad ∈ L²(m|_Γ)`, `grad(θ) ∈ TH`: for every smooth `φ` that vanishes on `H` outside a compact
  subset of the relative interior `Γ°`, and every `v ∈ TH`,
  `∫_Γ g ∂_v φ dm = −∫_Γ (grad · v) φ dm`. Such a `grad` is unique `m`-a.e.
* Mathlib has no Sobolev traces. The trace `tr` of `g` is carried as data and characterized by
  Green's identity (Theorem 5 with `η = g`): for every smooth tangent field `X` on `ℝ^N` and every
  polytope region `Ω = {θ ∈ H : ⟪a_j, θ⟫ ≥ 0 ∀ j}` used by the paper,
  `∫_Ω (∇_H g · X + g div_H X) dm = ∑_j ∫_{Ω ∩ {⟪a_j,θ⟫ = 0}} tr (X · ν_j) dσ`, with `ν_j` the
  outward unit conormal of the `j`-th face (`GreenOn`). The regions are `Γ` itself and every
  pure-option region `Γ_i(q) = {θ ∈ Γ : q_i θ_i ≥ q_k θ_k ∀ k}`, `q ∈ ℝ^N_{++}` (whose interior
  boundaries are the interfaces `Γ_i ∩ Γ_j` of `T_ij`, p. 15). For `g ∈ H¹(Γ°)` the trace exists
  on every such boundary and two-sided traces agree on interior interfaces; a single function
  (the precise, quasi-continuous representative of `g`) restricts to all of them at once, and it
  is determined `σ`-a.e. on each face by these identities. This is an encoding of the paper's
  convention, not an extra hypothesis on `g`.
* The paper's primitives come from `F` (`λ(Θ) = E[∑_j V_j ∣ Θ]`, bounded because `V` is,
  positive because `F` has no mass at `0`). Here `(λ, g, s)` are abstract and the standing
  assumptions keep exactly those properties: `λ` measurable, `0 ≤ λ ≤ C` on `Γ`, `λ > 0`
  `G`-a.e. Supplies are read `s ≫ 0` (every coordinate positive), and `N ≥ 2` (p. 5).
-/

/-- The polytope region `{θ ∈ H : ⟪a_j, θ⟫ ≥ 0 for every j}`. -/
def polyRegion {N : ℕ} {ι : Type} (a : ι → Pt N) : Set (Pt N) :=
  {θ | θ ∈ hyperplane N ∧ ∀ j, 0 ≤ dot (a j) θ}

/-- The constraints `θ_k ≥ 0` cutting `Γ` out of `H`. -/
def simplexConstraints (N : ℕ) : Fin N → Pt N := fun k => basisVec k

/-- The constraints cutting the pure-option region `Γ_i(q)` out of `H`: `θ_k ≥ 0` for all `k`
and `q_i θ_i − q_k θ_k ≥ 0` for `k ≠ i`. -/
noncomputable def regionConstraints {N : ℕ} (q : Pt N) (i : Fin N) :
    Fin N ⊕ {k : Fin N // k ≠ i} → Pt N :=
  Sum.elim (fun k => basisVec k) (fun k => q i • basisVec i - q k.1 • basisVec k.1)

/-- Green's identity (Theorem 5 with `η = g`) on the region cut out by `a`, with `tr` on its
boundary faces, against every smooth tangent field `X`. -/
def GreenOn {N : ℕ} {ι : Type} [Fintype ι] (g : Pt N → ℝ) (grad : Pt N → Pt N)
    (tr : Pt N → ℝ) (a : ι → Pt N) : Prop :=
  (∀ j, IntegrableOn tr (polyRegion a ∩ {θ | dot (a j) θ = 0}) (surf N)) ∧
    ∀ X : Pt N → Pt N, ContDiff ℝ ∞ X → (∀ θ, X θ ∈ tangentSpace N) →
      ∫ θ in polyRegion a, (dot (grad θ) (X θ) + g θ * divH X θ) ∂(volH N) =
        ∑ j, ∫ θ in polyRegion a ∩ {θ | dot (a j) θ = 0},
          tr θ * dot (X θ) (conormalOf (a j)) ∂(surf N)

/-- `grad` is the weak gradient of `g` along `Γ` (tested against smooth functions vanishing on
`H` outside a compact subset of `Γ°`). -/
def IsWeakGradΓ {N : ℕ} (g : Pt N → ℝ) (grad : Pt N → Pt N) : Prop :=
  ∀ φ : Pt N → ℝ, ContDiff ℝ ∞ φ →
    (∃ K : Set (Pt N), IsCompact K ∧ K ⊆ relInterior N ∧
      ∀ θ ∈ hyperplane N, θ ∉ K → φ θ = 0) →
    ∀ v ∈ tangentSpace N,
      ∫ θ in simplex N, g θ * fderiv ℝ φ θ v ∂(volH N) =
        -∫ θ in simplex N, dot (grad θ) v * φ θ ∂(volH N)

/-- Assumption 1 (p. 10): `g` is a probability density on `Γ` (w.r.t. `m`), strictly positive
a.e., and `g` and its first weak derivatives along `Γ` are square-integrable. -/
def Assumption1 {N : ℕ} (g : Pt N → ℝ) (grad : Pt N → Pt N) : Prop :=
  ∫ θ in simplex N, g θ ∂(volH N) = 1 ∧
    (∀ᵐ θ ∂((volH N).restrict (simplex N)), 0 < g θ) ∧
    MemLp g 2 ((volH N).restrict (simplex N)) ∧
    (∀ θ, grad θ ∈ tangentSpace N) ∧
    MemLp grad 2 ((volH N).restrict (simplex N)) ∧
    IsWeakGradΓ g grad

/-- `tr` is the Sobolev trace of `g` on `∂Γ` and on the boundaries of every pure-option region
(characterized by Green's identity). -/
def IsTraceOf {N : ℕ} (g : Pt N → ℝ) (grad : Pt N → Pt N) (tr : Pt N → ℝ) : Prop :=
  GreenOn g grad tr (simplexConstraints N) ∧
    ∀ q : Pt N, (∀ i, 0 < q i) → ∀ i, GreenOn g grad tr (regionConstraints q i)

/-- Primitives `(λ, g, s)`, with the weak gradient and the trace of `g` carried as data. -/
structure Primitives (N : ℕ) where
  /-- the weight `λ` -/
  lam : Pt N → ℝ
  /-- the density `g` of `G` w.r.t. `m` on `Γ` -/
  g : Pt N → ℝ
  /-- the weak gradient `∇_H g` -/
  grad : Pt N → Pt N
  /-- the Sobolev trace of `g` -/
  tr : Pt N → ℝ
  /-- the supply vector `s` -/
  s : Pt N

/-- The type distribution `G = g · m|_Γ`. -/
noncomputable def Primitives.G {N : ℕ} (P : Primitives N) : Measure (Pt N) :=
  ((volH N).restrict (simplex N)).withDensity (fun θ => ENNReal.ofReal (P.g θ))

/-- The standing assumptions: `N ≥ 2`, `s ≫ 0`, Assumption 1 with trace, and `λ` measurable,
bounded, nonnegative on `Γ` and positive `G`-a.e. -/
def Primitives.Standing {N : ℕ} (P : Primitives N) : Prop :=
  2 ≤ N ∧ (∀ i, 0 < P.s i) ∧ Assumption1 P.g P.grad ∧ IsTraceOf P.g P.grad P.tr ∧
    Measurable P.lam ∧ (∀ θ ∈ simplex N, 0 ≤ P.lam θ) ∧
    (∃ C : ℝ, ∀ θ ∈ simplex N, P.lam θ ≤ C) ∧ ∀ᵐ θ ∂P.G, 0 < P.lam θ

end TargetingNoTransfers


