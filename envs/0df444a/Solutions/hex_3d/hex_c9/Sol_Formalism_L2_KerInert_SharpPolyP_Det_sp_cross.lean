-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.Det.sp_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:11:28.157317+00:00
-- url     : https://prove2.me/submissions/0505a1a6-948e-40d3-a6d1-e74e9bec2458

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}
variable {n : ℕ} (e : Fin n × Fin n → σ)
variable {e}
namespace Formalism.L2.KerInert.SharpPolyP.Det
theorem _root_.solution [DecidableEq σ] {D g h : MvPolynomial σ K} (hD : D = g * h) {v w : σ} (hvw : v ≠ w)
    (hgv : degreeOf v g = 1) (hgw : degreeOf w g = 0) (hhv : degreeOf v h = 0) (hhw : degreeOf w h = 1)
    (hm : degreeOf v (rename (fun u => if u = w then v else u) D) ≤ 1) : False := by
  have hg0 : g ≠ 0 := by intro h0; rw [h0, degreeOf_zero] at hgv; exact absurd hgv (by norm_num)
  have hh0 : h ≠ 0 := by intro h0; rw [h0, degreeOf_zero] at hhw; exact absurd hhw (by norm_num)
  have hgr : rename (fun u => if u = w then v else u) g = g := by
    have := hom_congr_vars (f₁ := (rename (R := K) (fun u => if u = w then v else u)).toRingHom) (f₂ := RingHom.id _)
      (p₁ := g) (p₂ := g) (by ext; simp) (fun i hi _ => by
        have hiw : i ≠ w := by
          intro e; rw [e, mem_vars_iff_degreeOf_ne_zero] at hi; exact hi hgw
        simp [hiw]) rfl
    simpa using this
  have hhr : rename (fun u => if u = w then v else u) h = rename (Equiv.swap v w) h := by
    have := hom_congr_vars (f₁ := (rename (R := K) (fun u => if u = w then v else u)).toRingHom)
      (f₂ := (rename (R := K) (Equiv.swap v w)).toRingHom)
      (p₁ := h) (p₂ := h) (by ext; simp) (fun i hi _ => by
        have hiv : i ≠ v := by
          intro e; rw [e, mem_vars_iff_degreeOf_ne_zero] at hi; exact hi hhv
        by_cases hiw : i = w
        · subst hiw; simp
        · simp [hiw, Equiv.swap_apply_of_ne_of_ne hiv hiw]) rfl
    simpa using this
  have hsw : degreeOf v (rename (Equiv.swap v w) h) = 1 := by
    have := degreeOf_rename_of_injective (p := h) (Equiv.swap v w).injective w
    rw [Equiv.swap_apply_right] at this
    rw [this, hhw]
  have hne : rename (Equiv.swap v w) h ≠ 0 := by
    intro h0
    apply hh0
    exact rename_injective _ (Equiv.swap v w).injective (by rw [h0, map_zero])
  rw [hD, map_mul, hgr, hhr, degreeOf_mul_eq hg0 hne, hgv, hsw] at hm
  omega
end Formalism.L2.KerInert.SharpPolyP.Det
