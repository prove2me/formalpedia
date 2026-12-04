-- Prove2me | solution 1 for GlobalTheory.PMon.Extract.blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:08.628325+00:00
-- url     : https://prove2.me/submissions/a12e6dcf-e37e-41bb-ba92-47eac0b9a48c

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Extract
namespace GlobalTheory.PMon.Extract
theorem _root_.solution {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {r : ℕ} (S : Subring R)
    (E U : Fin r → GL n R) (d : n × Fin r → R) (hd : ∀ x, IsUnit (d x))
    (W W' : Matrix (n × Fin r) (n × Fin r) R) (hW : ∀ i j, W i j ∈ S) (hW' : ∀ i j, W' i j ∈ S)
    (hWW : W * W' = 1)
    (h : Matrix.blockDiagonal (fun m => (E m : Matrix n n R)) =
      Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d * W) (m : Fin r) :
    ∃ V : GL n R, (∀ i j, (V : Matrix n n R) i j ∈ S) ∧ (∀ i j, ((V⁻¹ : GL n R) : Matrix n n R) i j ∈ S) ∧
      (E m : Matrix n n R) = (U m : Matrix n n R) * Matrix.diagonal (fun j => d (j, m)) * (V : Matrix n n R) := by
  classical
  set M : Fin r → Matrix n n R := fun m => (U m : Matrix n n R) * Matrix.diagonal (fun j => d (j, m)) with hM
  set Mi : Fin r → Matrix n n R := fun m =>
    Matrix.diagonal (fun j => (((hd (j, m)).unit⁻¹ : Rˣ) : R)) * (((U m)⁻¹ : GL n R) : Matrix n n R) with hMi
  have hMiM : ∀ m, Mi m * M m = 1 := by
    intro m
    calc Mi m * M m = Matrix.diagonal (fun j => (((hd (j, m)).unit⁻¹ : Rˣ) : R)) *
          ((((U m)⁻¹ : GL n R) : Matrix n n R) * (U m : Matrix n n R)) * Matrix.diagonal (fun j => d (j, m)) := by
          simp only [hM, hMi, Matrix.mul_assoc]
      _ = 1 := by
          rw [Units.inv_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext j
          exact IsUnit.val_inv_mul _
  have hMMi : ∀ m, M m * Mi m = 1 := by
    intro m
    calc M m * Mi m = (U m : Matrix n n R) * ((Matrix.diagonal (fun j => d (j, m)) *
          Matrix.diagonal (fun j => (((hd (j, m)).unit⁻¹ : Rˣ) : R))) * (((U m)⁻¹ : GL n R) : Matrix n n R)) := by
          simp only [hM, hMi, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun j => d (j, m) * (((hd (j, m)).unit⁻¹ : Rˣ) : R)) = fun _ => (1 : R) := by
            funext j
            exact IsUnit.mul_val_inv _
          rw [this, Matrix.diagonal_one, Matrix.one_mul, Units.mul_inv]
  have hdiag : Matrix.diagonal d = Matrix.blockDiagonal (fun m => Matrix.diagonal fun j => d (j, m)) := by
    rw [Matrix.blockDiagonal_diagonal]
  have h' : Matrix.blockDiagonal (fun m => (E m : Matrix n n R)) = Matrix.blockDiagonal M * W := by
    rw [h, hdiag, Matrix.blockDiagonal_mul]
  set Vm : Fin r → Matrix n n R := fun m => Mi m * (E m : Matrix n n R) with hVm
  set Vm' : Fin r → Matrix n n R := fun m => (((E m)⁻¹ : GL n R) : Matrix n n R) * M m with hVm'
  have hVV : ∀ m, Vm m * Vm' m = 1 := by
    intro m
    simp only [hVm, hVm', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E m : Matrix n n R), Units.mul_inv, Matrix.one_mul, hMiM]
  have hV'V : ∀ m, Vm' m * Vm m = 1 := by
    intro m
    simp only [hVm, hVm', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M m), hMMi, Matrix.one_mul, Units.inv_mul]
  have hWb : W = Matrix.blockDiagonal Vm := by
    have hone : Matrix.blockDiagonal Mi * Matrix.blockDiagonal M = 1 := by
      rw [← Matrix.blockDiagonal_mul]
      simp only [hMiM]
      exact Matrix.blockDiagonal_one
    calc W = (Matrix.blockDiagonal Mi * Matrix.blockDiagonal M) * W := by rw [hone, Matrix.one_mul]
      _ = Matrix.blockDiagonal Mi * Matrix.blockDiagonal (fun m => (E m : Matrix n n R)) := by
          rw [Matrix.mul_assoc, ← h']
      _ = Matrix.blockDiagonal Vm := by rw [← Matrix.blockDiagonal_mul, hVm]
  have hW'b : W' = Matrix.blockDiagonal Vm' := by
    have hone : Matrix.blockDiagonal Vm' * W = 1 := by
      rw [hWb, ← Matrix.blockDiagonal_mul]
      simp only [hV'V]
      exact Matrix.blockDiagonal_one
    calc W' = (Matrix.blockDiagonal Vm' * W) * W' := by rw [hone, Matrix.one_mul]
      _ = Matrix.blockDiagonal Vm' := by rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
  refine ⟨⟨Vm m, Vm' m, hVV m, hV'V m⟩, ?_, ?_, ?_⟩
  · intro i j
    have hij := hW (i, m) (j, m)
    rw [hWb, Matrix.blockDiagonal_apply_eq] at hij
    exact hij
  · intro i j
    have hij := hW' (i, m) (j, m)
    rw [hW'b, Matrix.blockDiagonal_apply_eq] at hij
    exact hij
  · show (E m : Matrix n n R) = (U m : Matrix n n R) * Matrix.diagonal (fun j => d (j, m)) * (Mi m * (E m : Matrix n n R))
    rw [← Matrix.mul_assoc]
    have := hMMi m
    simp only [hM] at this
    rw [this, Matrix.one_mul]
end GlobalTheory.PMon.Extract
