-- Prove2me | Definitions.hex_2b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldOfRay
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldOfRay
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:18:22.576219+00:00
-- url     : https://prove2.me/theorems/2b905bb4-2282-56ca-914b-fa0518b6c908
-- title:
--   Contains Ray Field Of Ray
-- statement:
--   Definitions and structural lemmas for Contains Ray Field Of Ray, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContainsRayFieldOfRay.lean

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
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
namespace GlobalTheory.FieldSize.RayNorm
open NumberField IsDedekindDomain GlobalTheory.NT
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end GlobalTheory.FieldSize.RayNorm
end


