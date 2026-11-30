-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.semidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:49:09.599255+00:00
-- url     : https://prove2.me/submissions/c6d2a670-282f-44a0-ac8c-2c56f0282133

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
import Theorems.hex_1b.hex_83.Thm_GlobalTheory_Amp_LemA_herm_add_l
import Theorems.hex_45.hex_42.Thm_GlobalTheory_Amp_LemA_herm_add_r
import Theorems.hex_f6.hex_c7.Thm_GlobalTheory_Amp_LemA_herm_conj
import Theorems.hex_f3.hex_03.Thm_GlobalTheory_Amp_LemA_hpk_herm
import Theorems.hex_2a.hex_5f.Thm_GlobalTheory_Amp_LemA_herm_e
import Theorems.hex_2d.hex_8b.Thm_GlobalTheory_Amp_LemA_herm_low
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_7a.Thm_Formalism_QuantumDeterminants_revCS
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}
namespace GlobalTheory.Amp.LemA
theorem _root_.solution (z y : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hy : ∀ a, herm (Hpk k r) y (fvec k r z a) = 0) : 0 ≤ (herm (Hpk k r) y y).re := by
  have hy1 : ∀ a, y (esI k r a) = 0 := fun a => by
    have := hy a.castSucc
    simp only [fvec, Fin.val_castSucc, a.isLt, dif_pos, Fin.eta] at this
    rwa [herm_e] at this
  have hy2 : herm (Hpk k r) y z = 0 := by
    have := hy (Fin.last r)
    simpa [fvec] using this
  set ξ : Fin (2 * r + k + 1) → ℂ := fun i => if i.val < r then -y i else 0 with hξ
  have hξ1 : ∀ i, r ≤ i.val → ξ i = 0 := fun i hi => by simp [hξ, not_lt.2 hi]
  have hξ2 : ∀ a, ξ (esI k r a) = 0 := fun a => hξ1 _ (by have := a.isLt; simp only [esI]; omega)
  have h1 : herm (Hpk k r) y ξ = 0 := herm_low _ _ hy1 hξ1
  have h2 : herm (Hpk k r) ξ y = 0 := by rw [← herm_conj hpk_herm, h1, star_zero]
  have h3 : herm (Hpk k r) ξ ξ = 0 := herm_low _ _ hξ2 hξ1
  have h4 : herm (Hpk k r) z ξ = 0 :=
    herm_low _ _ (fun a => hz _ (Or.inr (by have := a.isLt; simp only [esI]; omega))) hξ1
  have h5 : herm (Hpk k r) ξ z = 0 := by rw [← herm_conj hpk_herm, h4, star_zero]
  have hm : inWb k r (y + ξ) := by
    rintro i (hi | hi)
    · simp [hξ, hi]
    · have e : i = esI k r ⟨2 * r + k - i.val, by omega⟩ := Fin.ext (by simp only [esI]; omega)
      rw [Pi.add_apply, hξ1 i (by omega), e, hy1, add_zero]
  have h6 : herm (Hpk k r) (y + ξ) (y + ξ) = herm (Hpk k r) y y := by
    rw [herm_add_l, herm_add_r, herm_add_r, h1, h2, h3]; ring
  by_contra hneg
  push Not at hneg
  have hT' : (herm (Hpk k r) z z).re < 0 := by unfold Tz at hT; linarith
  have := Formalism.QuantumDeterminants.revCS k r z (y + ξ) hz hm hT' (by rwa [h6])
  rw [herm_add_l, hy2, h5, add_zero, map_zero] at this
  have h7 : 0 < Tz k r (y + ξ) := by unfold Tz; rw [h6]; linarith
  nlinarith [mul_pos hT h7]
end GlobalTheory.Amp.LemA
