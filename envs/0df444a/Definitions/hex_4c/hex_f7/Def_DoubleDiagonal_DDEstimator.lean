-- Prove2me | Definitions.hex_4c.hex_f7.Def_DoubleDiagonal_DDEstimator
-- name    : DoubleDiagonal_DDEstimator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:25.376418+00:00
-- url     : https://prove2.me/theorems/4cf79539-9b2e-58e2-91d7-4f4d261fb359
-- title:
--   Double Diagonal (DD) estimator
-- statement:
--   The Double Diagonal estimator (20) as a function of the four cohort booking rates $Q_{dz}$: $\widehat{GTE}_{DD}=(Q_{11}+Q_{01})/\alpha_L-(Q_{10}+Q_{00})/(1-\alpha_L)$.
-- source:
--   arXiv:2610.41294v1, Section 6, equation (20), p. 8 (PDF 8)

import Mathlib

/-!
# The Double Diagonal estimator (Chawla–Syrgkanis, (20))

arXiv:2610.41294v1, Section 6, equation (20), p. 8.
-/

namespace DoubleDiagonal

/-- The Double Diagonal (DD) estimator (20), p. 8, as a linear combination of the four cohort
booking rates `Q d z` (customer cohort `d`, listing cohort `z`; `1` = treatment):
`(Q_11 + Q_01)/α_L − (Q_10 + Q_00)/(1 − α_L)`. -/
noncomputable def ddEstimator (αL : ℝ) (Q : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (Q 1 1 + Q 0 1) / αL - (Q 1 0 + Q 0 0) / (1 - αL)

end DoubleDiagonal


