-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.integrand_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:48.142401+00:00
-- url     : https://prove2.me/submissions/85048987-584d-48d2-ad14-86e22a9bdd50

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_69.hex_2a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_UH_inv
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of
import Theorems.hex_c0.hex_34.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_UH_inv_eq
import Theorems.hex_45.hex_38.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_UW_inv
import Theorems.hex_82.hex_87.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_psi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (c : ℂ) {π : Mx k r → (Wp →L[ℂ] Wp)}
    {π' : Mx k r → (Wq →L[ℂ] Wq)} {F : Mx k r → (Wq →L[ℂ] Wp)} (hπ : ContinuousOn π (UWset k r z))
    (hπ' : ContinuousOn π' (UWset k r z')) (hF : ContinuousOn F (UH (Hpk k r))) :
    ContinuousOn (fun x : Mx k r × Q4 k r => integrand z z' c π π' F x.1 x.2) (UH (Hpk k r) ×ˢ S4 z z') := by
  have c0 : Continuous (fun x : Mx k r × Q4 k r => x.1) := continuous_fst
  have c1 : Continuous (fun x : Mx k r × Q4 k r => (Matrix.of x.2.1.1 : Mx k r)) :=
    continuous_of.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have c2 : Continuous (fun x : Mx k r × Q4 k r => (Matrix.of x.2.1.2 : Mx k r)) :=
    continuous_of.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have c3 : Continuous (fun x : Mx k r × Q4 k r => (Matrix.of x.2.2.1 : Mx k r)) :=
    continuous_of.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c4 : Continuous (fun x : Mx k r × Q4 k r => (Matrix.of x.2.2.2 : Mx k r)) :=
    continuous_of.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have a1 : Continuous (fun x : Mx k r × Q4 k r =>
      psi k r z c (Matrix.of x.2.1.2) * star (psi k r z' c (Matrix.of x.2.2.2))) :=
    ((continuous_psi z c).comp c2).mul (continuous_star.comp ((continuous_psi z' c).comp c4))
  have a2 : ContinuousOn (fun x : Mx k r × Q4 k r => π (Matrix.of x.2.1.1)) (UH (Hpk k r) ×ˢ S4 z z') :=
    hπ.comp c1.continuousOn (fun x hx => hx.2.1)
  have harg : ContinuousOn (fun x : Mx k r × Q4 k r =>
      (Matrix.of x.2.1.1)⁻¹ * (Matrix.of x.2.1.2)⁻¹ * x.1 * Matrix.of x.2.2.2 * Matrix.of x.2.2.1)
      (UH (Hpk k r) ×ˢ S4 z z') := by
    have hc : Continuous (fun x : Mx k r × Q4 k r =>
        (Hpk k r * (Matrix.of x.2.1.1 : Mx k r)ᴴ * Hpk k r) * (Hpk k r * (Matrix.of x.2.1.2 : Mx k r)ᴴ * Hpk k r) * x.1 *
          Matrix.of x.2.2.2 * Matrix.of x.2.2.1) := by
      exact ((((((continuous_const.matrix_mul c1.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
        ((continuous_const.matrix_mul c2.matrix_conjTranspose).matrix_mul continuous_const)).matrix_mul c0).matrix_mul
        c4).matrix_mul c3)
    refine hc.continuousOn.congr ?_
    intro x hx
    simp only
    rw [UH_inv_eq hx.2.1.1, UH_inv_eq hx.2.2.1.1]
  have a3 : ContinuousOn (fun x : Mx k r × Q4 k r =>
      F ((Matrix.of x.2.1.1)⁻¹ * (Matrix.of x.2.1.2)⁻¹ * x.1 * Matrix.of x.2.2.2 * Matrix.of x.2.2.1))
      (UH (Hpk k r) ×ˢ S4 z z') := by
    refine hF.comp harg ?_
    intro x hx
    exact UH_mul (UH_mul (UH_mul (UH_mul (UH_inv hx.2.1.1) (UH_inv hx.2.2.1.1)) hx.1) hx.2.2.2.2.1) hx.2.2.2.1.1
  have a4 : ContinuousOn (fun x : Mx k r × Q4 k r => π' (Matrix.of x.2.2.1)⁻¹) (UH (Hpk k r) ×ˢ S4 z z') := by
    have hinv : ContinuousOn (fun x : Mx k r × Q4 k r => ((Matrix.of x.2.2.1 : Mx k r))⁻¹) (UH (Hpk k r) ×ˢ S4 z z') := by
      have hc : Continuous (fun x : Mx k r × Q4 k r => Hpk k r * (Matrix.of x.2.2.1 : Mx k r)ᴴ * Hpk k r) :=
        (continuous_const.matrix_mul c3.matrix_conjTranspose).matrix_mul continuous_const
      refine hc.continuousOn.congr ?_
      intro x hx
      simp only
      rw [UH_inv_eq hx.2.2.2.1.1]
    exact hπ'.comp hinv (fun x hx => UW_inv hx.2.2.2.1)
  exact a1.continuousOn.smul (a2.clm_comp (a3.clm_comp a4))
end Formalism.MainNotions.LowestKTypeMultiplicity
