-- Prove2me | solution 1 for Formalism.L2.Th1.H.SelfDualCovolume_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:33.037776+00:00
-- url     : https://prove2.me/submissions/c89ff33a-7d10-4343-87cb-ca905ff8b7b8

import Definitions.hex_68.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DiagIntegrable
import Definitions.hex_02.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SelfDualCovolumeProof
import Theorems.hex_8e.hex_6e.Thm_Formalism_L2_Th1_H_UC_img_neg
import Theorems.hex_e1.hex_b3.Thm_Formalism_L2_Th1_H_UC_relIdx_self
import Theorems.hex_a4.hex_02.Thm_Formalism_L2_Th1_H_UC_data_neg
import Theorems.hex_1a.hex_4a.Thm_Formalism_L2_Th1_H_UC_inter_self
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_62.hex_c0.Thm_Formalism_L2_Th1_H_UC_const_value
import Theorems.hex_2d.hex_b8.Thm_Formalism_L2_Th1_H_UC_gaussIntegrable
import Theorems.hex_6b.hex_48.Thm_Formalism_L2_Th1_H_UC_kerPNonzero
import Theorems.hex_c9.hex_f3.Thm_Formalism_L2_Th1_H_UC_kerPTh
import Theorems.hex_b1.hex_de.Thm_Formalism_L2_Th1_H_UC_latA_idx_ne
import Theorems.hex_48.hex_8f.Thm_Formalism_L2_Th1_H_UC_norm_sum_phi
import Theorems.hex_93.hex_44.Thm_Formalism_L2_Th1_H_UC_sqrt_card
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : SelfDualCovolume := by
  intro V _ _ _ _ _ μ _ H Λ α hH hP hL hsd hα hLine D hD hb
  have hU := UC.data_neg hH hP hsd hα
  obtain ⟨S, hS⟩ := (repsExist V _ _ (UC.latA_idx_ne hL hU)).1
  have hD' : IsAddFundamentalDomain
      (Λ ⊓ imgLat ((LinearEquiv.neg ℂ : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) Λ : AddSubgroup V) D μ := by
    rw [UC.img_neg, inf_idem]
    exact hD
  obtain ⟨c, hc, hval⟩ := UC.const_value μ hL hU hLine hD' hb hS
  have hcard := UC.sqrt_card hL hU hS
  have hphi := UC.norm_sum_phi hU hS
  rw [UC.img_neg, UC.relIdx_self] at hval hcard
  rw [UC.img_neg] at hc

  obtain ⟨w, z, hwz⟩ := UC.kerPNonzero V H Λ α hH hP hL hsd hα
  have hm := (UC.kerPTh V H Λ α hH hP hL hα w).2
  have hc' := hc _ hm
  rw [UC.inter_self hH hα hm.2] at hc'
  have h1 : kerP H α Λ (-z) w = c * kerP H α Λ z w := by
    have := congrFun hc' z
    simpa [pullInv] using this
  have h2 : kerP H α Λ z w = c * kerP H α Λ (-z) w := by
    have := congrFun hc' (-z)
    simpa [pullInv] using this
  have hc2 : c * c = 1 := by
    rw [h1, ← mul_assoc] at h2
    exact (mul_right_cancel₀ hwz (by rw [one_mul]; exact h2)).symm
  have hcn : ‖c‖ = 1 := by
    have h := congrArg norm hc2
    rw [norm_mul, norm_one] at h
    nlinarith [norm_nonneg c]
  have hγ : 0 < ∫ z, wt H z ∂μ := (UC.gaussIntegrable V μ H hH hP Real.pi Real.pi_pos).2
  have hdt0 : LinearMap.det ((LinearEquiv.smulOfNeZero ℂ V 2 two_ne_zero : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' _).ne_zero
  have hn := congrArg norm hval
  rw [norm_mul, norm_mul, norm_mul, norm_div, hcn, hphi, hcard, Complex.norm_real, Complex.norm_real,
    norm_inv, Complex.norm_real] at hn
  simp only [Nat.cast_one, Real.sqrt_one, norm_one, inv_one, one_mul] at hn
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (le_of_lt hγ)] at hn
  rw [hn]
  have : ‖LinearMap.det ((LinearEquiv.smulOfNeZero ℂ V 2 two_ne_zero : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hdt0
  field_simp
end Formalism.L2.Th1.H
