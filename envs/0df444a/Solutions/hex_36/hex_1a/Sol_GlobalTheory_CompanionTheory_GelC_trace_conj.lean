-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.trace_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:55:10.038863+00:00
-- url     : https://prove2.me/submissions/7963d5f6-21da-45d3-92b9-a004604c05dd

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_a8.hex_8f.Thm_GlobalTheory_CompanionTheory_GelC_trace_cent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {A : Type*} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution (e : Matrix (Fin n) (Fin n) A) (r : A) (N M : Matrix (Fin n) (Fin n) ℂ) (hNM : N * M = 1) (hMN : M * N = 1)
    (h : ∀ p b, ∑ a, N p a • (e a b * r) = ∑ d, N d b • (r * e p d)) (m : ℕ) :
    r * (e ^ m).trace = (e ^ m).trace * r := by
  set φ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) A := (algebraMap ℂ A).mapMatrix with hφ
  have hφa : ∀ X, φ X = X.map (algebraMap ℂ A) := fun X => rfl
  set Rm : Matrix (Fin n) (Fin n) A := Matrix.diagonal fun _ => r with hRm
  have hNm : φ N * φ M = 1 := by rw [← map_mul, hNM, map_one]
  have hMn : φ M * φ N = 1 := by rw [← map_mul, hMN, map_one]
  have hcomm : ∀ X, Rm * φ X = φ X * Rm := by
    intro X
    ext i j
    simp [hRm, hφa, Matrix.diagonal_mul, Matrix.mul_diagonal, Algebra.commutes]
  have hrel : φ N * e * Rm = Rm * e * φ N := by
    ext p b
    have h0 := h p b
    simp only [Algebra.smul_def] at h0
    rw [hRm, Matrix.mul_diagonal, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    simp only [Matrix.diagonal_mul, hφa, map_apply]
    rw [Finset.sum_congr rfl fun x _ => mul_assoc _ _ _, h0]
    exact Finset.sum_congr rfl fun d _ => Algebra.commutes _ _
  have h1 : Rm * e = φ N * e * φ M * Rm := by
    calc Rm * e = Rm * e * (φ N * φ M) := by rw [hNm, mul_one]
      _ = (Rm * e * φ N) * φ M := by rw [mul_assoc (Rm * e)]
      _ = φ N * e * Rm * φ M := by rw [hrel]
      _ = φ N * e * φ M * Rm := by
          rw [mul_assoc _ Rm, hcomm]
          simp only [mul_assoc]
  have hS : Commute (φ M * Rm) e := by
    show φ M * Rm * e = e * (φ M * Rm)
    rw [mul_assoc, h1]
    simp only [← mul_assoc]
    rw [hMn, one_mul]
  have hSm : φ M * Rm * e ^ m = e ^ m * (φ M * Rm) := hS.pow_right m
  have h2 : Rm * e ^ m = φ N * e ^ m * φ M * Rm := by
    calc Rm * e ^ m = φ N * (φ M * Rm * e ^ m) := by
          simp only [← mul_assoc]
          rw [hNm, one_mul]
      _ = φ N * (e ^ m * (φ M * Rm)) := by rw [hSm]
      _ = _ := by simp only [mul_assoc]
  have t1 : (Rm * e ^ m).trace = r * (e ^ m).trace := by
    simp [Matrix.trace, hRm, Matrix.diagonal_mul, Finset.mul_sum]
  have t2 : ∀ X : Matrix (Fin n) (Fin n) A, (X * Rm).trace = X.trace * r := by
    intro X
    simp [Matrix.trace, hRm, Matrix.mul_diagonal, Finset.sum_mul]
  have t3 : (φ N * e ^ m * φ M).trace = (e ^ m).trace := by
    rw [mul_assoc, hφa N, trace_cent, ← hφa, mul_assoc, hMn, mul_one]
  rw [← t1, h2, t2, t3]
end GlobalTheory.CompanionTheory.GelC
