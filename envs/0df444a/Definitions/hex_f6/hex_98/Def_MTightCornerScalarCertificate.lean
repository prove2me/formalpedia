-- Prove2me | Definitions.hex_f6.hex_98.Def_MTightCornerScalarCertificate
-- name    : MTightCornerScalarCertificate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:51:55.548757+00:00
-- url     : https://prove2.me/theorems/f6983c3b-b1ff-59e5-8395-df455e573887
-- title:
--   Matroid prophet module Submission.TightCorner.ScalarCertificate
-- statement:
--   Module `Submission.TightCorner.ScalarCertificate` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ScalarCertificate.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ac.hex_53.Def_MTightCornerTilts
import Definitions.hex_d9.hex_a8.Def_MTightCornerLogCrossCheck
import Definitions.hex_96.hex_fa.Def_MTightCornerExactFraction

namespace TightCorner

/-- The fully checked scalar certificate for the shipped tight-corner tuple. -/
theorem exact_scalar_certificate :
    coeff B = recordRatio ∧
    (2 : ℚ)⁻¹ ^ 293 < coeff B ∧
    coeff B > shea ∧
    (∀ n : ℕ, (8 + 8 + 2 * 18 + 1) * n + (8 + 18 + 1) = 53 * n + 27) ∧
    ScalarPremises ∧
    0 < d ∧ d < logPartial zeta 20 ∧
    Real.log ((A / (u * v) : ℚ) : ℝ) < (mu : ℝ) * (-Real.log (p : ℝ)) ∧
    Real.log ((((1 - p) / (w * v)) : ℚ) : ℝ) < (nu : ℝ) * (-Real.log (p : ℝ)) := by
  exact ⟨coeff_eq_recordRatio, coeff_gt_baseline, coeff_gt_shea,
    (fun n => (seed_lengths n).2.2.2.2), scalar_premises, decay_pos, decay_lt_partial20, generator_log_check, witness_log_check⟩

end TightCorner


