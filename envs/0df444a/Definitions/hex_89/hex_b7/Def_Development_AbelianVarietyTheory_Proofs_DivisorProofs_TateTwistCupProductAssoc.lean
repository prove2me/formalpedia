-- Prove2me | Definitions.hex_89.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssoc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T00:36:47.083125+00:00
-- url     : https://prove2.me/theorems/89b778ec-0153-5569-8352-c26b7793154d
-- title:
--   Tate Twist Cup Product Assoc
-- statement:
--   Definitions and structural lemmas for Tate Twist Cup Product Assoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductAssoc.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductAssocOfPairingAssocStatement
import Definitions.hex_96.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductNaturalInSheafComplexPairingStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_2b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafComplexPairingTensorAssocDescStatement
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTateTwistResolutionTensorFlatStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_83.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionPairingSpecAndCupUniqueStatement
import Definitions.hex_d6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionMapExistsUniqueHomotopyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.CupAssoc
def trPair {q : ℕ} {I J : Cx (ZMod q)} {k k' : ℤ} (h : k = k') (μ : Pair I J (res _ (tw q k))) :
    Pair I J (res _ (tw q k')) := h ▸ μ
end GlobalTheory.EtC.CupAssoc


