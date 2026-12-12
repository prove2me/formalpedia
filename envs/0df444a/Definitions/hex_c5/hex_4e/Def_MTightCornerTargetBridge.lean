-- Prove2me | Definitions.hex_c5.hex_4e.Def_MTightCornerTargetBridge
-- name    : MTightCornerTargetBridge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:40:00.678668+00:00
-- url     : https://prove2.me/theorems/c54e0fa9-71e0-5c0b-a0c2-48dbf4f84e4c
-- title:
--   Matroid prophet module Submission.TightCorner.TargetBridge
-- statement:
--   Module `Submission.TightCorner.TargetBridge` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/TargetBridge.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_7e.hex_ec.Def_MTightCornerReduction
import Definitions.hex_96.hex_fa.Def_MTightCornerExactFraction

namespace OAI.MatroidProphet

/-- The missing algorithmic result reduces to a universal hidden-vector guarantee at exactly
    the certificate coefficient, with the complete adversarial assumptions of the comparator. -/
theorem exact_target_from_fixed_vector
    (h : FixedVectorAt (TightCorner.recordRatio : ℝ)) :
    OneSampleAt (TightCorner.recordRatio : ℝ) :=
  oneSampleAt_of_fixedVectorAt h

end OAI.MatroidProphet


