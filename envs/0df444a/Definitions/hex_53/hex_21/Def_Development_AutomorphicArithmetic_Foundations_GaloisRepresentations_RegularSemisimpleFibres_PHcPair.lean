-- Prove2me | Definitions.hex_53.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PHcPair
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PHcPair
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T03:30:08.560218+00:00
-- url     : https://prove2.me/theorems/5321f8c7-2a46-54a6-b7de-8f7825613ffd
-- title:
--   PHc Pair
-- statement:
--   Definitions and structural lemmas for PHc Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PHcPair.lean

import Definitions.hex_38.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_SuppBCOfMix
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldZeroAndAddStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsIrrCharAddStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldInductionIrreducibleStatement
import Definitions.hex_92.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingAddNatPosSymmStatement
import Definitions.hex_e7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsIsCharEqAddOfPairNeZeroStatement
import Definitions.hex_e1.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_StarVirtualCharacterEqApplyInvStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BI GlobalTheory.Shin
namespace UpperTheory.Gal.InertialTypesAlt
section Group
variable {G : Type} [Group G] [Finite G]
end Group
section Hc
variable {F : Type} [Field F] [Finite F]
end Hc
end UpperTheory.Gal.InertialTypesAlt


