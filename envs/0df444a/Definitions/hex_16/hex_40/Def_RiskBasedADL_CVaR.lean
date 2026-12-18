-- Prove2me | Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
-- name    : RiskBasedADL_CVaR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:24.828898+00:00
-- url     : https://prove2.me/theorems/1640aa4d-6733-5bfc-a998-f356838c7842
-- title:
--   VaR and CVaR (Definition 2.15), monotone risk measures (Definition 2.17), problems (9) and (10)
-- statement:
--   **Definition 2.15 (p. 15).** For a random variable $Z$ and $\beta\in(0,1)$:
--   $$\mathrm{VaR}_\beta(Z)=\inf\{z\in\mathbb R: P(Z\le z)\ge\beta\},\qquad \mathrm{CVaR}_\beta(Z)=\frac1{1-\beta}\int_\beta^1\mathrm{VaR}_u(Z)\,du.$$
--
--   **Definition 2.17 (p. 16).** A risk measure $\rho$ is monotone if $Z_1\le Z_2$ a.s. implies $\rho(Z_1)\le\rho(Z_2)$. By footnote 5, $\rho$ is extended-real valued on integrable random variables.
--
--   **Problems (9) and (10).** Minimize $\mathrm{CVaR}_\beta(L(x,p_T))$, respectively $\rho(L(x,p_T))$, over $x\in X$.
--
--   **Formalization Note** The quantile integral runs over $(\beta,1)$. It is applied only to integrable losses, whose quantile function is integrable there. $\rho$ maps every random variable to $[-\infty,\infty]$, but monotonicity is required only between integrable ones. This is a paper-local definition, because the published CVaR rows use the Rockafellar–Uryasev or lower-tail AVaR forms.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Definitions 2.15 and 2.17, eqs. (9)–(10), pp. 15–16

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

open MeasureTheory

namespace RiskBasedADL

/-- **Value-at-Risk** (arXiv:2603.15963v2, Definition 2.15, p. 15):
`VaR_β(Z) = inf {z ∈ ℝ : P(Z ≤ z) ≥ β}`, the left `β`-quantile of `Z`.

**Formalization Note** `P.real` is the probability as a real number. For `β ∈ (0, 1)` and a
random variable `Z` the set is nonempty and bounded below, so the infimum is the left quantile;
the definition is only used at levels in `(0, 1)`. -/
noncomputable def VaR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (β : ℝ) : ℝ :=
  sInf {z : ℝ | β ≤ P.real {ω | Z ω ≤ z}}

/-- **Conditional Value-at-Risk** (arXiv:2603.15963v2, Definition 2.15, p. 15):
`CVaR_β(Z) = (1/(1 − β)) ∫_β^1 VaR_u(Z) du`, the quantile integral of the left quantile.

**Formalization Note** The integral is over `(β, 1)` (the endpoint `u = 1` is Lebesgue-null).
For an integrable `Z` (the paper defines CVaR only for integrable `Z`) the quantile function
`u ↦ VaR_u(Z)` is integrable on `(β, 1)`, so the Bochner integral is the genuine integral; every
use below applies it to an integrable loss. -/
noncomputable def CVaR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (β : ℝ) : ℝ :=
  (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, VaR P Z u

/-- **Monotone risk measure** (arXiv:2603.15963v2, Definition 2.17, p. 16, with footnote 5):
`ρ` assigns an extended real number to random variables and `Z₁ ≤ Z₂` a.s. implies
`ρ(Z₁) ≤ ρ(Z₂)`, for integrable `Z₁, Z₂`.

**Formalization Note** Footnote 5 interprets `ρ` as extended-real valued on integrable random
variables: `ρ` is a function on all random variables, but monotonicity is only required between
integrable ones, so the values on non-integrable inputs are unconstrained and never used. No
convexity, translation invariance or finiteness is imposed. -/
def IsMonotoneRiskMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → EReal) : Prop :=
  ∀ Z₁ Z₂ : Ω → ℝ, Integrable Z₁ P → Integrable Z₂ P → Z₁ ≤ᵐ[P] Z₂ → ρ Z₁ ≤ ρ Z₂

namespace SingleAssetModel

variable {n : ℕ} (M : SingleAssetModel n)

/-- `x` **solves the CVaR-ADL problem (9)** at level `β` (p. 15): `x ∈ X` and
`CVaR_β(L(x, p_T)) ≤ CVaR_β(L(y, p_T))` for every `y ∈ X`. -/
def SolvesCVaR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ M.feasible ∧ ∀ y ∈ M.feasible,
    CVaR P (fun ω => M.loss x (pT ω)) β ≤ CVaR P (fun ω => M.loss y (pT ω)) β

/-- `x` **solves the risk-based ADL problem (10)** for the risk measure `ρ` (p. 16): `x ∈ X` and
`ρ(L(x, p_T)) ≤ ρ(L(y, p_T))` for every `y ∈ X`. -/
def SolvesRisk {Ω : Type*} (ρ : (Ω → ℝ) → EReal) (pT : Ω → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ M.feasible ∧ ∀ y ∈ M.feasible,
    ρ (fun ω => M.loss x (pT ω)) ≤ ρ (fun ω => M.loss y (pT ω))

end SingleAssetModel

end RiskBasedADL


