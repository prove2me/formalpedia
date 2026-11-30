-- Prove2me | solution 1 for PI.OrbJet.AU.E_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:41.052887+00:00
-- url     : https://prove2.me/submissions/430d6242-0666-4f35-bc63-d9c84dd27be2

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Theorems.hex_d9.hex_46.Thm_PI_OrbJet_AU_subst_rename
import Theorems.hex_0c.hex_f4.Thm_PI_OrbJet_AU_cc_bsum
import Theorems.hex_c6.hex_c1.Thm_PI_OrbJet_AU_beAll_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_08.Thm_PI_OrbShared_ExpSum_eS_sum
import Theorems.hex_d2.hex_0d.Thm_PI_OrbShared_ExpSum_subst_eS
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff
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
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {N0 N1 : ℕ} (R : Finset (Pl D)) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) (hcc : ∀ r ∈ R, constantCoeff (be r) = 0) :
    subst (logPl D p (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (beAll D p R sg be)) =
      ∏ r ∈ R, rename (pE D p r (Fin N0 × Fin N1)) (Eorb D p (N0 := N0) (N1 := N1) (sg r) (be r)) := by
  haveI : Finite (Pl D × Fin N0 × Fin N1) := inferInstance
  have hL : HasSubst (logPl D p (β := Fin N0 × Fin N1)) := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v => ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    show logPl D p v 0 = 0
    simp [logPl, JetTdeg, eq_comm (a := (0 : Pl D × Fin N0 × Fin N1 →₀ ℕ))]
  have hG : ∀ r ∈ R, constantCoeff (sg r • bsum D p (N0 := N0) (N1 := N1) (be r)) = 0 :=
    fun r hr => cc_bsum D p (sg r) (be r) (hcc r hr)
  have hRG : ∀ r ∈ R, constantCoeff (rename (pE D p r (Fin N0 × Fin N1)) (sg r • bsum D p (N0 := N0) (N1 := N1) (be r))) = 0 := by
    intro r hr
    rw [MvPowerSeries.rename_eq_subst]
    exact MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.HasSubst.X_comp _)
      (fun i => MvPowerSeries.constantCoeff_X _) (hG r hr)
  rw [beAll_eq]
  change subst (logPl D p (β := Fin N0 × Fin N1)) (PI.OrbShared.ExpSum.eS _) = _
  rw [PI.OrbShared.ExpSum.eS_sum _ _ hRG, ← MvPowerSeries.coe_substAlgHom hL, map_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [MvPowerSeries.coe_substAlgHom]
  have h1 : PI.OrbShared.ExpSum.eS (rename (pE D p r (Fin N0 × Fin N1)) (sg r • bsum D p (N0 := N0) (N1 := N1) (be r))) =
      rename (pE D p r (Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (sg r • bsum D p (N0 := N0) (N1 := N1) (be r))) := by
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst]
    exact (PI.OrbShared.ExpSum.subst_eS (MvPowerSeries.HasSubst.X_comp _) _ (hG r hr)).symm
  rw [h1]
  have h2 := subst_rename D p 1 r (OJ.expS ℂ_[p] (sg r • bsum D p (N0 := N0) (N1 := N1) (be r)))
  simp only [map_one, one_mul] at h2
  rw [h2]
  rfl
end PI.OrbJet.AU
