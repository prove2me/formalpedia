-- Prove2me | Definitions.hex_96.hex_fa.Def_MTightCornerExactFraction
-- name    : MTightCornerExactFraction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:16:55.700987+00:00
-- url     : https://prove2.me/theorems/96fac719-2712-51af-aa61-78eae3711535
-- title:
--   Matroid prophet module Submission.TightCorner.ExactFraction
-- statement:
--   Module `Submission.TightCorner.ExactFraction` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ExactFraction.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_67.hex_9f.Def_MTightCornerParameters

namespace TightCorner

/-- The exact main-branch coefficient at the shipped tuple, kept as `coeff B`
    (its expanded numerator/denominator are thousands of digits at 1024 phases). -/
def recordRatio : ℚ := coeff B

set_option maxHeartbeats 2000000 in
theorem coeff_eq_recordRatio : coeff B = recordRatio := rfl

/-- The leaderboard constant is strictly stronger than the legacy bottlebrushes `2⁻³⁸`
certificate, so that weaker bound cannot discharge the exact target by monotonicity. -/
theorem recordRatio_gt_legacySharp : ((2 : ℚ) ^ 38)⁻¹ < recordRatio := by
  unfold recordRatio
  refine lt_trans ?_ coeff_gt_139
  norm_num [coeff, slack, loss, gamma, epsilon, bY, toll, alpha, cub, p, h, phases, K, nu, t, boost, tau, theta, kappa, rho, mu, u, w, v, d]

end TightCorner


