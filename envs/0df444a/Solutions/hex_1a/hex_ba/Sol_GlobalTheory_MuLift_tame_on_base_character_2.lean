-- Prove2me | solution 2 for GlobalTheory.MuLift.tame_on_base_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:24:26.14507+00:00
-- url     : https://prove2.me/submissions/25d170bd-d394-4ea4-be41-fea8b1e908b7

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
import Theorems.hex_74.hex_30.Thm_GlobalTheory_StepLaw_div_or_isConjPl_div
import Theorems.hex_5d.hex_56.Thm_GlobalTheory_TameProd_tameOn_of_tame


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.MuLift
theorem _root_.solution {T0 : Type} {L : LevCh D T0} {μ0 : T0} (hL : L.Is μ0) (j : Fin D.R.m) {e : AE D}
    (he : IsIdemSum e L.Pg) : TameOn (L.mu0 ((j : ℕ) + 1)) e L.Pg fun PP => (L.chi ((j : ℕ) + 1) PP)⁻¹ := by
  have hM := L.C.isMu0 j
  refine GlobalTheory.TameProd.tameOn_of_tame D _ (L.C.mu0 j) e L.Pg _ (hL.mu0 j) hM.tame he ?_ (hL.chi j)
  intro PP h1 h2
  refine hM.unr PP fun k hk => ?_
  rcases GlobalTheory.StepLaw.div_or_isConjPl_div D L.C.P k PP hk with h | ⟨PP', h, hc⟩
  · exact h1 ((hL.Pg PP).2 ⟨k, h⟩)
  · exact h2 ⟨PP', (hL.Pg PP').2 ⟨k, h⟩, hc⟩
end GlobalTheory.MuLift
