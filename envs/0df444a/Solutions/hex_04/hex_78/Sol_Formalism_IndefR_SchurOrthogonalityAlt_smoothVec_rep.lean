-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.smoothVec_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:45.766124+00:00
-- url     : https://prove2.me/submissions/be5d8720-e46e-4bc2-a93e-20e290316ac9

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_12.hex_74.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_mul
import Theorems.hex_ae.hex_1c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_conj_prod_exp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_53.hex_b3.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_prod_exp_mem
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) (g : Gt V τ) {w : M.H τ}
    (hw : SmoothVec (lieAt V τ) (M.rep τ) w) : SmoothVec (lieAt V τ) (M.rep τ) (M.rep τ (gm g) w) := by
  intro k Xs hX
  have hgu : IsUnit (gm g) := Units.isUnit _
  have hgd := (Matrix.isUnit_iff_isUnit_det _).1 hgu
  have hG : (gm g)ᴴ * gramAt D V τ * gm g = gramAt D V τ := gm_mem g
  have hY : ∀ i, (gm g)⁻¹ * Xs i * gm g ∈ lieAt V τ := by
    intro i
    have hXi : (Xs i)ᴴ * gramAt D V τ + gramAt D V τ * Xs i = 0 := hX i
    have e1 : gramAt D V τ * (gm g)⁻¹ = (gm g)ᴴ * gramAt D V τ := by
      calc gramAt D V τ * (gm g)⁻¹ = (gm g)ᴴ * gramAt D V τ * (gm g * (gm g)⁻¹) := by
            rw [← Matrix.mul_assoc, hG]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hgd, Matrix.mul_one]
    have e2 : ((gm g)⁻¹)ᴴ * gramAt D V τ = gramAt D V τ * gm g := by
      calc ((gm g)⁻¹)ᴴ * gramAt D V τ = ((gm g)⁻¹)ᴴ * ((gm g)ᴴ * gramAt D V τ * gm g) := by rw [hG]
        _ = (gm g * (gm g)⁻¹)ᴴ * gramAt D V τ * gm g := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hgd]; simp
    show ((gm g)⁻¹ * Xs i * gm g)ᴴ * gramAt D V τ + gramAt D V τ * ((gm g)⁻¹ * Xs i * gm g) = 0
    calc ((gm g)⁻¹ * Xs i * gm g)ᴴ * gramAt D V τ + gramAt D V τ * ((gm g)⁻¹ * Xs i * gm g)
        = (gm g)ᴴ * (Xs i)ᴴ * (((gm g)⁻¹)ᴴ * gramAt D V τ) + (gramAt D V τ * (gm g)⁻¹) * Xs i * gm g := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (gm g)ᴴ * ((Xs i)ᴴ * gramAt D V τ + gramAt D V τ * Xs i) * gm g := by
          rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hXi]; simp
  have hsm : ContDiff ℝ ∞ (fun t : Fin k → ℝ => M.rep τ (gm g)
      (M.rep τ (List.ofFn fun i => NormedSpace.exp (t i • ((gm g)⁻¹ * Xs i * gm g))).prod w)) :=
    ((M.rep τ (gm g)).restrictScalars ℝ).contDiff.comp (hw k (fun i => (gm g)⁻¹ * Xs i * gm g) hY)
  convert hsm using 1
  funext t
  have hP := Formalism.IndefR.PeterssonHilbertSpace.sm_prod_exp_mem (gramAt D V τ) k Xs (fun i => hX i) t
  have hQ := Formalism.IndefR.PeterssonHilbertSpace.sm_prod_exp_mem (gramAt D V τ) k (fun i => (gm g)⁻¹ * Xs i * gm g)
    (fun i => hY i) t
  have hc := conj_prod_exp (gm g) hgu k Xs t
  have e : (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod * gm g =
      gm g * (List.ofFn fun i => NormedSpace.exp (t i • ((gm g)⁻¹ * Xs i * gm g))).prod := by
    rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hgd, Matrix.one_mul]
  show M.rep τ (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod (M.rep τ (gm g) w) =
    M.rep τ (gm g) (M.rep τ (List.ofFn fun i => NormedSpace.exp (t i • ((gm g)⁻¹ * Xs i * gm g))).prod w)
  rw [← ContinuousLinearMap.comp_apply, ← rep_mul M τ hP (gm_mem g), e, rep_mul M τ (gm_mem g) hQ,
    ContinuousLinearMap.comp_apply]
end Formalism.IndefR.SchurOrthogonalityAlt
