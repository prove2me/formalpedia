-- Prove2me | Definitions.hex_26.hex_a5.Def_MOAIProbabilityMatroidProphetResidualConstants
-- name    : MOAIProbabilityMatroidProphetResidualConstants
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:41:17.27198+00:00
-- url     : https://prove2.me/theorems/26a51706-7a18-56ac-8016-db7e8003ad1a
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Residual.Constants
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Residual.Constants` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Residual/Constants.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_f9.hex_b3.Def_MOAIProbabilityMatroidProphetConstants
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OAI

namespace MatroidProphet

/-- Residual size threshold `δ`. -/
noncomputable def residualDelta : ℝ := 1 / 16

theorem residual_error_constant :
    densityRate / (2 * densityThreshold) + residualError ≤ transferError := by
  norm_num [densityRate, densityThreshold, ruleKappa, residualError, transferError]

end MatroidProphet

end OAI


