-- Prove2me | Definitions.hex_f9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:22:03.777333+00:00
-- url     : https://prove2.me/theorems/f96d1ae0-a2e1-5ee1-bf16-91340abc1d31
-- title:
--   Levi Form Log Norm Positive
-- statement:
--   Definitions and structural lemmas for Levi Form Log Norm Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogNormPositive.lean

import Mathlib
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.L2DbarEstimates
open scoped Matrix
namespace GlobalTheory.FubiniStudyPos
end GlobalTheory.FubiniStudyPos


