-- Prove2me | Definitions.hex_10.hex_47.Def_actuarial_kmGreenwoodVariance
-- name    : actuarial_kmGreenwoodVariance
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T07:25:31.574588+00:00
-- url     : https://prove2.me/theorems/1047fc56-9954-4e7b-9606-d0dcf3069b75
-- title:
--   Greenwood uncertainty and finite restricted survival: kmGreenwoodVariance
-- statement:
--   Greenwood's classical plug-in variance uses squared product-limit survival multiplied by the cumulative coefficient. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   \widehat{\mathrm{Var}}(S_n)=S_n^2G_n
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 267. Society of Actuaries, Mortality Differences by Handedness, Transactions of the Society of Actuaries 45 (1993), p. 267, https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf; Kaplan and Meier, Nonparametric Estimation from Incomplete Observations (1958), Journal of the American Statistical Association 53, pp. 457-481. Parent topic: At-risk exposure and deaths with administrative censoring, product-limit survival estimator and Greenwood variance correction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e7.hex_33.Def_actuarial_kmSurvival
import Definitions.hex_d1.hex_8b.Def_actuarial_kmGreenwoodSum

namespace ActuarialValuation

noncomputable def kmGreenwoodVariance (risk deaths : ℕ → ℝ) (n : ℕ) : ℝ := (kmSurvival risk deaths n)^2 * kmGreenwoodSum risk deaths n

end ActuarialValuation


