-- Prove2me | solution 1 for GlobalTheory.FockGauss.summable_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:50:34.562457+00:00
-- url     : https://prove2.me/submissions/82d51525-e862-4a60-93d8-79b77d6c22ed

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
import Theorems.hex_f9.hex_b8.Thm_GlobalTheory_FockGauss_exists_bound
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_FockGauss_DegLt_mono
import Theorems.hex_ef.hex_31.Thm_GlobalTheory_FockGauss_norm_X_mul_le
import Theorems.hex_86.hex_35.Thm_GlobalTheory_FockGauss_norm_quadMul_le
import Theorems.hex_c6.hex_47.Thm_GlobalTheory_FockGauss_gaussPoly_mul
import Theorems.hex_16.hex_5a.Thm_GlobalTheory_FockGauss_degLt_pow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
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
attribute [local simp] GlobalTheory.FockSeq.diag_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss
variable {P Q : ℕ} (F : Fock (Ix P Q)) (A : Matrix (Fin P) (Fin Q) ℂ)
variable (x : Ix P Q → ℂ)
namespace GlobalTheory.FockGauss
theorem _root_.solution (h : (1 - Aᴴ * A).PosDef) :
    Summable fun n : ℕ => (n.factorial : ℂ)⁻¹ • F.ι (gaussPoly A x ^ n) := by
  obtain ⟨r, hr0, hr1, h1, h2⟩ := exists_bound h
  set T : ℝ := ∑ i, ∑ j, Complex.normSq (A i j) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  set C : ℝ := ∑ l, ‖x l‖ with hC
  let g : ℝ → ℝ := fun u => √(u * T + r * (1 + u)) + C * √(2 * u + u ^ 2)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 < 1 := by simpa [g, Real.sqrt_lt' one_pos] using hr1
  obtain ⟨s, hs0, hs1⟩ := exists_between hg0
  have hev := ((hg.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hs0
  refine summable_of_ratio_norm_eventually_le hs1 (hev.mono fun n hn => ?_)
  have hd : DegLt (2 * (n + 1)) (gaussPoly A x ^ n) := (degLt_pow A x n).mono (by omega)
  have hm : (0 : ℝ) < n + 1 := by positivity
  have b1 := norm_quadMul_le F A hr0.le h1 h2 (n + 1) _ hd
  have b2 : ‖F.ι (∑ l, x l • (X l * gaussPoly A x ^ n))‖ ≤
      C * (√(((2 * (n + 1) : ℕ) : ℝ) + 1) * ‖F.ι (gaussPoly A x ^ n)‖) := by
    rw [map_sum, hC, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun l _ => ?_
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_X_mul_le F hd l) (norm_nonneg _)
  have s1 : √(((n + 1 : ℕ) : ℝ) * T + r * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1))) =
      (n + 1) * √(1 / (n + 1) * T + r * (1 + 1 / (n + 1))) := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
    congr 1; push_cast; field_simp
  have s2 : √(((2 * (n + 1) : ℕ) : ℝ) + 1) = (n + 1) * √(2 * (1 / (n + 1)) + (1 / (n + 1)) ^ 2) := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
    congr 1; push_cast; field_simp
  have b3 : ‖F.ι (gaussPoly A x ^ (n + 1))‖ ≤ (n + 1) * (s * ‖F.ι (gaussPoly A x ^ n)‖) := by
    rw [pow_succ', gaussPoly_mul, map_add]
    refine (norm_add_le_of_le b1 b2).trans ?_
    rw [← hT, s1, s2]
    calc _ = (n + 1) * (g (1 / (n + 1)) * ‖F.ι (gaussPoly A x ^ n)‖) := by simp only [g]; ring
      _ ≤ _ := by gcongr; exact hn.le
  rw [norm_smul, norm_smul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast, Nat.factorial_succ]
  calc _ ≤ ((((n + 1) * n.factorial : ℕ) : ℝ))⁻¹ * ((n + 1) * (s * ‖F.ι (gaussPoly A x ^ n)‖)) := by gcongr
    _ = _ := by push_cast; field_simp
end GlobalTheory.FockGauss
