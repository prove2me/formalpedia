-- Prove2me | solution 1 for GroundTheory.Automorphic.Measures.modularCharacter_blockUpper_eq_det_adUnipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:28:33.547255+00:00
-- url     : https://prove2.me/submissions/41e43881-98c0-46c6-8a8d-95602ebd93b0

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Theorems.hex_59.hex_8f.Thm_P2M_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper_of_mem_borel__c97a33a12eeb
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_9f.hex_4f.Thm_GroundTheory_Automorphic_Measures_det_adUnipotent_of_mem_borel
import Theorems.hex_c3.hex_97.Thm_GroundTheory_Automorphic_Measures_distribHaarChar_det_adUnipotent_of_mem_integralGL
import Theorems.hex_45.hex_9c.Thm_GroundTheory_Automorphic_Measures_modularCharacter_eq_one_of_mem_integralGL
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_98.hex_36.Thm_GroundTheory_Automorphic_Iwasawa_borel_le_blockUpper
import Theorems.hex_07.hex_f1.Thm_GroundTheory_Automorphic_Measures_modulus_units
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk


attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}
variable (F n β)
variable {F n β}
namespace GroundTheory.Automorphic.Measures
theorem _root_.solution (hβ : Monotone β) (p : blockUpper F n β) :
    modularCharacter p = distribHaarChar F (LinearEquiv.det (adUnipotent p)) := by
  obtain ⟨b, hb, k, hk, hbk⟩ := exists_borel_mul_integralGL F n (p : GL (Fin n) F)
  let b' : blockUpper F n β := ⟨b, borel_le_blockUpper F n hβ hb⟩
  have hkP : k ∈ blockUpper F n β := by
    have : k = b⁻¹ * (p : GL (Fin n) F) := by
      rw [hbk]
      group
    rw [this]
    exact mul_mem (inv_mem b'.2) p.2
  let k' : blockUpper F n β := ⟨k, hkP⟩
  have hp : p = b' * k' := Subtype.ext hbk
  have hχ : distribHaarChar F (LinearEquiv.det (adUnipotent p)) =
      distribHaarChar F (LinearEquiv.det (adUnipotent b')) *
        distribHaarChar F (LinearEquiv.det (adUnipotent k')) := by
    rw [← adUnipotentHom_apply, hp, map_mul, map_mul, map_mul]
    rfl
  rw [hχ, hp, map_mul, modularCharacter_eq_one_of_mem_integralGL k' hk,
    distribHaarChar_det_adUnipotent_of_mem_integralGL k' hk, mul_one, mul_one,
    modularCharacter_blockUpper_of_mem_borel' b' hb, ← modulus_units,
    det_adUnipotent_of_mem_borel b' hb, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_mul, inv_apply_self_of_mem_borel F n hb, map_inv₀, div_eq_mul_inv]
end GroundTheory.Automorphic.Measures
