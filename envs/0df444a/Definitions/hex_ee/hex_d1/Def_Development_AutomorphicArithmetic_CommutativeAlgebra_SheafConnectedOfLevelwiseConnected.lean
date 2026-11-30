-- Prove2me | Definitions.hex_ee.hex_d1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SheafConnectedOfLevelwiseConnected
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_SheafConnectedOfLevelwiseConnected
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:52.875916+00:00
-- url     : https://prove2.me/theorems/eed19838-68f2-4ec7-8462-0febff0d66c7
-- title:
--   Sheaf Connected Of Levelwise Connected
-- statement:
--   Definitions and structural lemmas for Sheaf Connected Of Levelwise Connected, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SheafConnectedOfLevelwiseConnected.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RedShDefs
import Definitions.hex_51.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CochainPullbackBijectiveOfTermwiseBijectiveInjec
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasicStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
section SlopeTestRemainingChoices
variable {R : Type} [CommRing R]
end SlopeTestRemainingChoices


