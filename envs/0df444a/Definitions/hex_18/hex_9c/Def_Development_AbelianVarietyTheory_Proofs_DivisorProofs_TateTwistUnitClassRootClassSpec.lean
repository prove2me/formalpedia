-- Prove2me | Definitions.hex_18.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:48.858761+00:00
-- url     : https://prove2.me/theorems/189c1152-3bf6-536e-beb3-32eb80931ca1
-- title:
--   Tate Twist Unit Class Root Class Spec
-- statement:
--   Definitions and structural lemmas for Tate Twist Unit Class Root Class Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistUnitClassRootClassSpec.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC
open ClsSpec
end GlobalTheory.EtC
end


