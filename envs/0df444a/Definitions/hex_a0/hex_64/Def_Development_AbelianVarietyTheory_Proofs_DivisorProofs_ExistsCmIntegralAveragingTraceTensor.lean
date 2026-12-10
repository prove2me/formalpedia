-- Prove2me | Definitions.hex_a0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmIntegralAveragingTraceTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmIntegralAveragingTraceTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:21:50.944976+00:00
-- url     : https://prove2.me/theorems/a064ab57-551c-583a-86f2-c2a551c70cec
-- title:
--   Exists Cm Integral Averaging Trace Tensor
-- statement:
--   Definitions and structural lemmas for Exists Cm Integral Averaging Trace Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmIntegralAveragingTraceTensor.lean

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open NumberField
namespace GlobalTheory
namespace TraceTensor
variable {E : Type} [Field E] [NumberField E]
end TraceTensor
end GlobalTheory


