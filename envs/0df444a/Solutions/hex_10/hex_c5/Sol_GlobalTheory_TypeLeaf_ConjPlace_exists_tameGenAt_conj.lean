-- Prove2me | solution 1 for GlobalTheory.TypeLeaf.ConjPlace.exists_tameGenAt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:05:32.757836+00:00
-- url     : https://prove2.me/submissions/2cc670cb-1f80-4b17-a882-f9c94b1b1c88

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedAway
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharpolyEqStatement
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReductionTeichmullerEmbeddingAtLocalisatioStatement
import Definitions.hex_35.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModLStatement
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualRepKerIsOpenStatement
import Definitions.hex_67.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFielStatement
import Definitions.hex_74.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePowStatement
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentationStatement
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
import Definitions.hex_07.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDense
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_TypeLeaf_ConjPlace_tameGenAt_move
import Theorems.hex_9b.hex_e8.Thm_GlobalTheory_TypeLeaf_ConjPlace_continuous_cConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_07.hex_5f.Thm_GlobalTheory_TwistDet_isConjPl_symm
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeLeaf GlobalTheory.TypeLeaf.ConjPlace
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open scoped Pointwise
namespace GlobalTheory.TypeLeaf.ConjPlace
theorem _root_.solution (D : D7) {P w : PlE D.host} (h : IsConjPl D.host P w) {γ : G D.host.E D.nd.Om}
    (hγ : TameGenAt (D.nd.plOm.1 w) γ) :
    ∃ g : G D.host.E D.nd.Om, TameGenAt (D.nd.plOm.1 P) (g * cConj D.ntw γ * g⁻¹) := by
  have h2 := isPlaceOver_moveVal_cc D.ntw (isConjPl_symm h) (D.nd.plOm.2 w)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := D.host.E) h2 (D.nd.plOm.2 P)
  have h3 := tameGenAt_move D.ntw.cc (cc_symm_mem D.ntw) (fun x => ⟨_, cc_algebraMap D.ntw x⟩) (cConj D.ntw)
    (cConj_apply D.ntw) (continuous_cConj D) hγ
  have h4 := tameGenAt_move g.toRingEquiv (fun x => ⟨x, g.symm.commutes x⟩) (fun x => ⟨x, g.commutes x⟩)
    (MulAut.conj g).toMonoidHom (fun _ _ => rfl) (by
      change Continuous fun x => g * x * g⁻¹
      fun_prop) h3
  have e : moveVal g.toRingEquiv (moveVal D.ntw.cc (D.nd.plOm.1 w)) = D.nd.plOm.1 P := by
    rw [← hg]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  rw [e] at h4
  exact ⟨g, h4⟩
end GlobalTheory.TypeLeaf.ConjPlace
