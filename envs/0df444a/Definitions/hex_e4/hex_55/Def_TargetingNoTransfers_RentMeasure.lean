-- Prove2me | Definitions.hex_e4.hex_55.Def_TargetingNoTransfers_RentMeasure
-- name    : TargetingNoTransfers_RentMeasure
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:50:14.485728+00:00
-- url     : https://prove2.me/theorems/e455e888-ba57-5a71-9538-c8d43de19846
-- title:
--   Supply costs $c=J^{-1}A$ (Definition 4) and the rent measure $\mu$ (equation (4))
-- statement:
--   For primitives and pure options $q$:
--   * $M_i=\int_{\Gamma_i}g\,d\theta$, $A_i=\int_{\Gamma_i}\theta_ig\lambda\,d\theta$, and for $i\ne j$, $T_{ij}=\int_{\Gamma_i\cap\Gamma_j}g\,\theta_i\,d\sigma\Big/\sqrt{q_i^2+q_j^2-\tfrac1N(q_i-q_j)^2}$ ($g$ by its trace);
--   * $J_{ii}=M_i+q_i\sum_{j\ne i}T_{ij}$, $J_{ij}=-q_jT_{ij}$; the supply costs are $c=J^{-1}A$ (**Definition 4**);
--   * the **rent measure**
--   $$\mu(A)=\int_{A\cap\Gamma}\theta^*\Big[(\lambda-\textstyle\sum_jc_j)g+\operatorname{div}\big((c-\theta\textstyle\sum_jc_j)g\big)\Big]d\theta-\int_{A\cap\partial\Gamma}\theta^*\,(c-\theta\textstyle\sum_jc_j)g\cdot\nu\,d\sigma,$$
--   with the divergence taken in $H$ and $\nu$ the outward unit conormal of $\partial\Gamma$ in $H$;
--   * the integral of $f$ against a finite signed measure $\mu$ is $\int f\,d\mu^+-\int f\,d\mu^-$.
--
--   **Formalization Note** The divergence of the $H^1$ field $Xg$, $X(\theta)=c-\theta\sum_jc_j$ smooth and tangent to $H$, is the weak divergence $X\cdot\nabla_Hg+g\operatorname{div}_HX$. The matrix inverse is Mathlib's (zero for a singular matrix); nothing assumes $J$ invertible, which is Fact 4. Both densities of $\mu$ are integrable under the standing assumptions.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, supply-cost objects and Definition 4, p. 15; rent measure (4), p. 16

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption

open MeasureTheory

namespace TargetingNoTransfers

/-!
# Supply costs `c = J⁻¹A` (Definition 4) and the rent measure `µ` (equation (4))

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: `M_i`, `A_i`, `T_ij`, `J`
(p. 15), Definition 4 (p. 15), the rent measure (4) (p. 16).

**Formalization Note.**
* Everything is computed from primitives `P` and the pure options `q` of the pure option
  mechanism (unique by Fact 1); theorems take `q` from a hypothesis `IsPureOptionMech`.
* `T_ij` integrates the trace `P.tr` of `g` over `Γ_i ∩ Γ_j` against `σ = surf N` (p. 44).
* `supplyCost P q = J⁻¹ A` (`Matrix.mulVec`) with Mathlib's matrix inverse (which is `0` for a singular `J`).
  Nothing here assumes `J` invertible; Fact 4 proves it.
* The rent measure is `µ = θ*[(λ − ∑_j c_j) g + div((c − θ∑_j c_j) g)] · m|_Γ −
  θ* (c − θ∑_j c_j) g·ν · σ|_∂Γ`. The divergence of the `H¹` field `X g`, `X(θ) = c − θ∑_j c_j`
  smooth and tangent to `H`, is the weak divergence `X · ∇_H g + g div_H X`; the boundary term
  uses the trace of `g`. Both densities are integrable under the standing assumptions
  (`g, ∇_H g ∈ L²` on the bounded `Γ`, `λ` bounded, `0 ≤ θ* ≤ 1`, the trace `σ`-integrable on
  `∂Γ`), so `withDensityᵥ` is the paper's measure.
* `sint μ f = ∫ f dμ⁺ − ∫ f dμ⁻` is the integral against a finite signed measure (Jordan parts).
-/

/-- `M_i = ∫_{Γ_i} g dθ`. -/
noncomputable def massM {N : ℕ} (P : Primitives N) (q : Pt N) (i : Fin N) : ℝ :=
  ∫ θ in region q i, P.g θ ∂(volH N)

/-- `A_i = ∫_{Γ_i} θ_i g λ dθ`. -/
noncomputable def valueA {N : ℕ} (P : Primitives N) (q : Pt N) (i : Fin N) : ℝ :=
  ∫ θ in region q i, θ i * P.g θ * P.lam θ ∂(volH N)

/-- `T_ij = ∫_{Γ_i ∩ Γ_j} g θ_i dσ / √(q_i² + q_j² − (q_i − q_j)²/N)` (used for `i ≠ j`). -/
noncomputable def interfaceT {N : ℕ} (P : Primitives N) (q : Pt N) (i j : Fin N) : ℝ :=
  (∫ θ in region q i ∩ region q j, P.tr θ * θ i ∂(surf N)) /
    Real.sqrt (q i ^ 2 + q j ^ 2 - (q i - q j) ^ 2 / N)

/-- The matrix `J`: `J_ii = M_i + q_i ∑_{j≠i} T_ij`, `J_ij = −q_j T_ij` (`i ≠ j`). -/
noncomputable def matJ {N : ℕ} (P : Primitives N) (q : Pt N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    if i = j then massM P q i + q i * ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), interfaceT P q i k
    else -(q j * interfaceT P q i j)

/-- Definition 4: the supply costs `c = J⁻¹ A`. -/
noncomputable def supplyCost {N : ℕ} (P : Primitives N) (q : Pt N) : Fin N → ℝ :=
  Matrix.mulVec (matJ P q)⁻¹ (fun i => valueA P q i)

/-- `c` as a point of `ℝ^N`. -/
noncomputable def costVec {N : ℕ} (P : Primitives N) (q : Pt N) : Pt N := mk (supplyCost P q)

/-- The tangent field `X(θ) = c − θ ∑_j c_j`. -/
noncomputable def costField {N : ℕ} (P : Primitives N) (q : Pt N) (θ : Pt N) : Pt N :=
  costVec P q - (∑ j, supplyCost P q j) • θ

/-- Density of `µ` on `Γ`: `θ*[(λ − ∑ c_j) g + div((c − θ∑c_j) g)]`. -/
noncomputable def rentDensity {N : ℕ} (P : Primitives N) (q : Pt N) (θ : Pt N) : ℝ :=
  thetaStar q θ *
    ((P.lam θ - ∑ j, supplyCost P q j) * P.g θ +
      (dot (costField P q θ) (P.grad θ) + P.g θ * divH (costField P q) θ))

/-- Density of the boundary part of `µ` on `∂Γ`: `θ* (c − θ∑c_j) g · ν` (trace of `g`). -/
noncomputable def rentBoundaryDensity {N : ℕ} (P : Primitives N) (q : Pt N) (θ : Pt N) : ℝ :=
  thetaStar q θ * (P.tr θ * dot (costField P q θ) (outerConormal θ))

/-- The rent measure (4). -/
noncomputable def rentMeasure {N : ℕ} (P : Primitives N) (q : Pt N) : SignedMeasure (Pt N) :=
  ((volH N).restrict (simplex N)).withDensityᵥ (rentDensity P q) -
    ((surf N).restrict (relBoundary N)).withDensityᵥ (rentBoundaryDensity P q)

/-- `∫ f dμ` for a finite signed measure `μ`: `∫ f dμ⁺ − ∫ f dμ⁻`. -/
noncomputable def sint {N : ℕ} (μ : SignedMeasure (Pt N)) (f : Pt N → ℝ) : ℝ :=
  ∫ θ, f θ ∂μ.toJordanDecomposition.posPart - ∫ θ, f θ ∂μ.toJordanDecomposition.negPart

end TargetingNoTransfers


