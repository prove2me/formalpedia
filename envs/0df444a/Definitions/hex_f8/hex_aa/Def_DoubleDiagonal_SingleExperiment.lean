-- Prove2me | Definitions.hex_f8.hex_aa.Def_DoubleDiagonal_SingleExperiment
-- name    : DoubleDiagonal_SingleExperiment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:30.437371+00:00
-- url     : https://prove2.me/theorems/f8aadea3-2ecb-5f96-bb44-075b3b2b8f44
-- title:
--   Single-type model: experimental steady state, cohort rates, DD(ε) and TSRN(ε)
-- statement:
--   Under Assumption 2 with $\alpha_C=1/2$: $D_1=a+s_C+(1+\varepsilon)s_T$, $D_2=a+s_C+s_T$, $F_1=(1-\alpha_L-s_C)-\alpha_Cs_C/D_1-(1-\alpha_C)s_C/D_2$ (31), $F_2=(\alpha_L-s_T)-\alpha_C(1+\varepsilon)s_T/D_1-(1-\alpha_C)s_T/D_2$ (32). $(s_C,s_T)$ is an experimental steady state when $0\le s_C\le1-\alpha_L$, $0\le s_T\le\alpha_L$ and $F_1=F_2=0$; `expSteadyState` is a chosen one (the paper asserts uniqueness; no closed form is used). The cohort rates there are $Q_{11}=\alpha_C(1+\varepsilon)s_T/D_1$, $Q_{10}=\alpha_Cs_C/D_1$, $Q_{01}=(1-\alpha_C)s_T/D_2$, $Q_{00}=(1-\alpha_C)s_C/D_2$, and $\widehat{GTE}_{DD}(\varepsilon)$, $\widehat{GTE}_{TSRN}(\varepsilon)$ are the estimators (20), (13) applied to them ((33)–(34)).
-- source:
--   arXiv:2610.41294v1, Section 7.2, equations (29)-(34), p. 11 (PDF 11)

import Mathlib
import Definitions.hex_f4.hex_fa.Def_DoubleDiagonal_TSRNEstimator
import Definitions.hex_4c.hex_f7.Def_DoubleDiagonal_DDEstimator

/-!
# The experimental steady state and the estimators in the single-type model
(Chawla–Syrgkanis, §7.2)

arXiv:2610.41294v1, Section 7.2, (29)–(34), p. 11, under Assumption 2 (pp. 9–10): one type on
each side, outside option `a`, control propensity `1`, treatment propensity `1 + ε`,
`α_C = 1/2`, listing treatment probability `α_L`.  `sC`, `sT` are the available masses of
control and treated listings.
-/

namespace DoubleDiagonal

/-- `D₁ = a + s_C + (1+ε) s_T`, the denominator for treated buyers (p. 11). -/
def denomTreated (a ε sC sT : ℝ) : ℝ := a + sC + (1 + ε) * sT

/-- `D₂ = a + s_C + s_T`, the denominator for control buyers (p. 11). -/
def denomControl (a sC sT : ℝ) : ℝ := a + sC + sT

/-- `F₁(ε, s_C, s_T) = (1 − α_L − s_C) − α_C s_C/D₁ − (1 − α_C) s_C/D₂` with `α_C = 1/2`,
(31), p. 11. -/
noncomputable def F1 (a αL ε sC sT : ℝ) : ℝ :=
  (1 - αL - sC) - (1 / 2) * (sC / denomTreated a ε sC sT)
    - (1 - 1 / 2) * (sC / denomControl a sC sT)

/-- `F₂(ε, s_C, s_T) = (α_L − s_T) − α_C (1+ε) s_T/D₁ − (1 − α_C) s_T/D₂` with `α_C = 1/2`,
(32), p. 11. -/
noncomputable def F2 (a αL ε sC sT : ℝ) : ℝ :=
  (αL - sT) - (1 / 2) * ((1 + ε) * sT / denomTreated a ε sC sT)
    - (1 - 1 / 2) * (sT / denomControl a sC sT)

/-- `(sC, sT)` is an experimental steady state (equations (29)–(32), p. 11): the available
masses lie in the physical range `0 ≤ s_C ≤ 1 − α_L`, `0 ≤ s_T ≤ α_L` (they cannot exceed the
cohort masses) and `F₁ = F₂ = 0`. -/
def IsExpSteadyState (a αL ε sC sT : ℝ) : Prop :=
  0 ≤ sC ∧ sC ≤ 1 - αL ∧ 0 ≤ sT ∧ sT ≤ αL ∧ F1 a αL ε sC sT = 0 ∧ F2 a αL ε sC sT = 0

/-- The experimental steady state `(s*_C(ε), s*_T(ε))`: a chosen pair satisfying
`IsExpSteadyState` (the paper's steady state is unique, §3.3 and §A.5; this is a choice, not a
closed form). -/
noncomputable def expSteadyState (a αL ε : ℝ) : ℝ × ℝ :=
  Classical.epsilon (fun p : ℝ × ℝ => IsExpSteadyState a αL ε p.1 p.2)

/-- `s*_C(ε)`, the steady-state available mass of control listings. -/
noncomputable def expSC (a αL ε : ℝ) : ℝ := (expSteadyState a αL ε).1

/-- `s*_T(ε)`, the steady-state available mass of treated listings. -/
noncomputable def expST (a αL ε : ℝ) : ℝ := (expSteadyState a αL ε).2

/-- The cohort booking rates at the experimental steady state (p. 11), `Q d z` from customer
cohort `d` to listing cohort `z` (`1` = treatment), with `α_C = 1/2`:
`Q₁₁ = α_C (1+ε) s_T/D₁`, `Q₁₀ = α_C s_C/D₁`, `Q₀₁ = (1−α_C) s_T/D₂`, `Q₀₀ = (1−α_C) s_C/D₂`. -/
noncomputable def singleCohortRate (a αL ε : ℝ) (d z : Fin 2) : ℝ :=
  let sC := expSC a αL ε
  let sT := expST a αL ε
  if d = 1 then
    (if z = 1 then (1 / 2) * ((1 + ε) * sT / denomTreated a ε sC sT)
      else (1 / 2) * (sC / denomTreated a ε sC sT))
  else
    (if z = 1 then (1 - 1 / 2) * (sT / denomControl a sC sT)
      else (1 - 1 / 2) * (sC / denomControl a sC sT))

/-- `GTE^_DD(ε)`, the DD estimator (20) at the experimental steady state, p. 11 (33). -/
noncomputable def ddEps (a αL ε : ℝ) : ℝ := ddEstimator αL (singleCohortRate a αL ε)

/-- `GTE^_TSRN(ε)`, the TSRN estimator (13) with `α_C = 1/2` at the experimental steady
state, p. 11 (34). -/
noncomputable def tsrnEps (a αL ε : ℝ) : ℝ := tsrnEstimator (1 / 2) αL (singleCohortRate a αL ε)

end DoubleDiagonal


