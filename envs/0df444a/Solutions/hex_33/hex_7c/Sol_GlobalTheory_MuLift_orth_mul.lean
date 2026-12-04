-- Prove2me | solution 1 for GlobalTheory.MuLift.orth_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:27:38.513628+00:00
-- url     : https://prove2.me/submissions/52ef9fb3-0f53-481f-b689-7b3b75d7e7ff

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameOnBaseCharacter
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open GlobalTheory GlobalTheory.MuLift
namespace GlobalTheory.MuLift
theorem _root_.solution {R : Type} [CommRing R] {e f : R} (he : e * e = e) (hf : f * f = f) (hef : e * f = 0)
    {p q p' q' : R} (hp : p * p' = 1) (hq : q * q' = 1) :
    (e * p + f * q + (1 - e - f)) * (e * p' + f * q' + (1 - e - f)) = 1 := by
  have eg : e * (1 - e - f) = 0 := by linear_combination -he - hef
  have fg : f * (1 - e - f) = 0 := by linear_combination -hf - hef
  have gg : (1 - e - f) * (1 - e - f) = 1 - e - f := by linear_combination -eg - fg
  linear_combination (p * p') * he + (q * q') * hf + (p * q' + q * p') * hef + (p + p') * eg + (q + q') * fg + gg +
    e * hp + f * hq
end GlobalTheory.MuLift
