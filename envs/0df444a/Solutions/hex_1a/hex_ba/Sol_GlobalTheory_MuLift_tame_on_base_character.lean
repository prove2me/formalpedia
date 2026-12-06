-- Prove2me | solution 1 for GlobalTheory.MuLift.tame_on_base_character
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:28.343506+00:00
-- url     : https://prove2.me/submissions/c9b5c3dc-353e-469d-85b1-26bf97eedce1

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
import Theorems.hex_74.hex_30.Thm_GlobalTheory_StepLaw_div_or_isConjPl_div
import Theorems.hex_5d.hex_56.Thm_GlobalTheory_TameProd_tameOn_of_tame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
theorem solution {T0 : Type} {L : LevCh D T0} {μ0 : T0} (hL : L.Is μ0) (j : Fin D.R.m) {e : AE D}
    (he : IsIdemSum e L.Pg) : TameOn (L.mu0 ((j : ℕ) + 1)) e L.Pg fun PP => (L.chi ((j : ℕ) + 1) PP)⁻¹ := by
  have hM := L.C.isMu0 j
  refine GlobalTheory.TameProd.tameOn_of_tame D _ (L.C.mu0 j) e L.Pg _ (hL.mu0 j) hM.tame he ?_ (hL.chi j)
  intro PP h1 h2
  refine hM.unr PP fun k hk => ?_
  rcases GlobalTheory.StepLaw.div_or_isConjPl_div D L.C.P k PP hk with h | ⟨PP', h, hc⟩
  · exact h1 ((hL.Pg PP).2 ⟨k, h⟩)
  · exact h2 ⟨PP', (hL.Pg PP').2 ⟨k, h⟩, hc⟩
