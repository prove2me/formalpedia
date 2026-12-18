-- Prove2me | Definitions.hex_f4.hex_fa.Def_DoubleDiagonal_TSRNEstimator
-- name    : DoubleDiagonal_TSRNEstimator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:25.191059+00:00
-- url     : https://prove2.me/theorems/f4fae256-c761-5931-8ecc-39e05fc7e0a0
-- title:
--   Naive two-sided randomization (TSRN) estimator
-- statement:
--   The TSRN estimator (13) as a function of the four cohort booking rates $Q_{dz}$: $\widehat{GTE}_{TSRN}=Q_{11}/(\alpha_C\alpha_L)-(Q_{01}+Q_{10}+Q_{00})/(1-\alpha_C\alpha_L)$.
-- source:
--   arXiv:2610.41294v1, Section 5.1, equation (13), p. 6 (PDF 6)

import Mathlib

/-!
# The naive two-sided randomization estimator (Chawla–Syrgkanis, (13))

arXiv:2610.41294v1, Section 5.1, equation (13), p. 6.
-/

namespace DoubleDiagonal

/-- The TSRN estimator (13), p. 6, as a linear combination of the four cohort booking rates
`Q d z` (customer cohort `d`, listing cohort `z`; `1` = treatment):
`Q_11/(α_C α_L) − (Q_01 + Q_10 + Q_00)/(1 − α_C α_L)`. -/
noncomputable def tsrnEstimator (αC αL : ℝ) (Q : Fin 2 → Fin 2 → ℝ) : ℝ :=
  Q 1 1 / (αC * αL) - (Q 0 1 + Q 1 0 + Q 0 0) / (1 - αC * αL)

end DoubleDiagonal


