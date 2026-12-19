-- Prove2me | solution 1 for CVQKD.Gaussian.betaSurvival_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:47.00422+00:00
-- url     : https://prove2.me/submissions/7c365a15-a576-48ee-8406-7b5222ed4c37

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Theorems.hex_c1.hex_22.Thm_CVQKD_Gaussian_betaIntegral_pos

noncomputable section

open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n) (j : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ betaSurvival n j η :=
  div_nonneg (betaTail_nonneg n j hη0 hη1) (betaIntegral_pos hn j).le
