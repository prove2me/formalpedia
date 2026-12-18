-- Prove2me | Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
-- name    : RiskBasedADL_PriceModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:09.993038+00:00
-- url     : https://prove2.me/theorems/f756e95f-9c32-5b6b-89a5-dab677c04906
-- title:
--   Assumption 2.3 (density of $p_T$ positive on $[p_\tau,\infty)$) and the expected-loss problem (6)
-- statement:
--   **Assumption 2.3 (p. 9).** The terminal price $p_T$ on a probability space $(\Omega,P)$ is integrable and has a density $f_T$ with $f_T(p)>0$ for every $p\ge p_\tau$.
--
--   **Problem (6).** Minimize $V(x)=\mathbb E[L(x,p_T)]$ over $X$.
--
--   **Formalization Note** The density is $P\circ p_T^{-1}=\mathrm{Leb}.\mathrm{withDensity}\,f$ for a measurable $f:\mathbb R\to[0,\infty]$, and $p_T$ is measurable. The expectation is a Bochner integral. Under Assumption 2.3, $L(x,p_T)$ is integrable, so the integral is the genuine expectation.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Assumption 2.3 and eq. (6), p. 9

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

open MeasureTheory
open scoped ENNReal

namespace RiskBasedADL

/-- **Assumption 2.3** (Regularity of `p_T`, arXiv:2603.15963v2, p. 9): the terminal price
`p_T : Ω → ℝ` on the probability space `(Ω, P)` is an integrable random variable that admits a
density `f_T` with `f_T(p) > 0` for `p ≥ pτ`.

**Formalization Note** "admits a density" is `P.map p_T = volume.withDensity f` for a measurable
`f : ℝ → ℝ≥0∞`; positivity is required at every `p ≥ pτ`, exactly as printed (nothing is assumed
below `pτ`). Measurability of `p_T` makes `P.map p_T` the law of `p_T`. -/
def Assumption23 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pτ : ℝ) (pT : Ω → ℝ) : Prop :=
  Measurable pT ∧ Integrable pT P ∧
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ P.map pT = volume.withDensity f ∧ ∀ p, pτ ≤ p → 0 < f p

namespace SingleAssetModel

variable {n : ℕ} (M : SingleAssetModel n)

/-- Expected loss `V(x) = E[L(x, p_T)]` (eq. (6), p. 9).

**Formalization Note** Bochner integral; under Assumption 2.3 `p_T` is integrable and
`0 ≤ L(x, p) ≤ ∑ᵢ (|qᵢ p^(e)_i| + |xᵢ pτ| + mᵢ + |qᵢ − xᵢ| |p|)`, so `L(x, p_T)` is integrable and
the integral is the genuine expectation. -/
noncomputable def expectedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∫ ω, M.loss x (pT ω) ∂P

/-- `x` **solves the expected-loss problem (6)** (p. 9): `x ∈ X` and `V(x) ≤ V(y)` for every
`y ∈ X`. -/
def SolvesExpectedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ M.feasible ∧ ∀ y ∈ M.feasible, M.expectedLoss P pT x ≤ M.expectedLoss P pT y

end SingleAssetModel

end RiskBasedADL


