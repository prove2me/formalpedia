-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmt6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:16:14.634656+00:00
-- url     : https://prove2.me/submissions/b635de79-7bea-4db3-a615-e411341fee8b

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_56.hex_ae.Thm_Formalism_MainNotions_ThetaNormsAndLinks_eSh_nonneg
import Theorems.hex_c1.hex_de.Thm_Formalism_MainNotions_ThetaNormsAndLinks_eSh_le
import Theorems.hex_8a.hex_39.Thm_Formalism_MainNotions_ThetaNormsAndLinks_zO_mem
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) (L : SizeData₂ D) (C : NChoice D) : ShareFromInputs D L C := by
  rintro ⟨hR, hG, hB, hT, hA, hS⟩ w j hj b
  have e0 := eSh_nonneg D
  have e1 := eSh_le D
  have r := hR w j hj b
  have bd := hB w j hj b
  have tr := hT w j hj b
  have k0 : 0 ≤ dK D (C.twI w) j b := Nat.cast_nonneg _
  have z0 : 0 ≤ d0 D (C.twI w) j b := Nat.cast_nonneg _
  refine ⟨?_, tr, ?_, ?_⟩
  · change dK D (C.twI w) j b / LiftErrorLocal.delq D ≤ 2 * d0 D (C.twI w) j b
    rcases le_or_gt (LiftErrorLocal.delq D) 0 with hδ | hδ
    · exact (div_nonpos_of_nonneg_of_nonpos k0 hδ).trans (by positivity)
    · rw [div_le_iff₀ hδ]
      have a1 : (1 - eSh D) * ((1 - eSh D) * dK D (C.twI w) j b) ≤
          (1 - eSh D) * ((Nat.card D.nexp.U : ℝ) * d0 D (C.twI w) j b) :=
        mul_le_mul_of_nonneg_left r (by linarith)
      have a2 : ((1 - eSh D) * (Nat.card D.nexp.U : ℝ)) * d0 D (C.twI w) j b ≤ LiftErrorLocal.delq D * d0 D (C.twI w) j b :=
        mul_le_mul_of_nonneg_right hG z0
      have a3 : (1 / 2) * dK D (C.twI w) j b ≤ (1 - eSh D) * ((1 - eSh D) * dK D (C.twI w) j b) := by
        have : (1 / 2 : ℝ) ≤ (1 - eSh D) * (1 - eSh D) := by nlinarith
        calc (1 / 2) * dK D (C.twI w) j b ≤ ((1 - eSh D) * (1 - eSh D)) * dK D (C.twI w) j b :=
              mul_le_mul_of_nonneg_right this k0
          _ = _ := by ring
      nlinarith
  · change d0 D (C.twI w) j b ≤ 2 * (D.what₂.D0 : ℝ)
    have hx : (1 : ℝ) ≤ L.sc.x ^ (L.sc.ez / 7) :=
      Real.one_le_rpow L.sc.one_lt_alt.le (by have := L.sc.ez_pos; positivity)
    have hE : Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) ≤ 1 / 2 := by
      have h1 : Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
      exact h1.trans h3
    have : Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) * d0 D (C.twI w) j b ≤ (1 / 2) * d0 D (C.twI w) j b :=
      mul_le_mul_of_nonneg_right hE z0
    have tr' : (dG D (C.twI w) j b : ℝ) = (D.what₂.D0 : ℝ) := by exact_mod_cast tr
    linarith
  · obtain ⟨c, hc⟩ := hA.1 (C.twI w) b
    rintro _ ⟨x, hx, rfl⟩
    have : IntegralHeckeForms.AO D.nexp (C.twI w) j b x = IntegralHeckeForms.zO D.nexp (C.twI w) j b c x := by
      simp only [IntegralHeckeForms.AO, IntegralHeckeForms.zO, IntegralHeckeForms.eO, IntegralHeckeForms.eG, hc, LinearMap.smul_apply, LinearMap.coe_restrictScalars,
        Nat.cast_smul_eq_nsmul]
      rw [map_nsmul, LinearMap.smul_apply]
    rw [this]
    exact zO_mem D _ j b (fun g => hS _ j hj b g) c x hx
end Formalism.MainNotions.ThetaNormsAndLinks
