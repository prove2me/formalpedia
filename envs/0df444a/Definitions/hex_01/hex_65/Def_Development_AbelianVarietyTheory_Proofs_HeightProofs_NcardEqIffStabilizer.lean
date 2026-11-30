-- Prove2me | Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:39:57.251968+00:00
-- url     : https://prove2.me/theorems/01659937-b8f7-4035-96e0-65107f49390d
-- title:
--   Ncard Eq Iff Stabilizer
-- statement:
--   Definitions and structural lemmas for Ncard Eq Iff Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NcardEqIffStabilizer.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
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
namespace GlobalTheory.FieldSize.RaySplit
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize GlobalTheory.NT
open scoped IntermediateField Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end GlobalTheory.FieldSize.RaySplit
end


