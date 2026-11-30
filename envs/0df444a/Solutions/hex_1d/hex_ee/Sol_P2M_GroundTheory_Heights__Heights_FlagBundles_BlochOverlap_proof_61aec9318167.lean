-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BlochOverlap_proof_61aec9318167
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:35:14.605927+00:00
-- url     : https://prove2.me/submissions/bb5d592f-56c9-4922-a7d2-c56876943f5b

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_e9.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBlochOverlap
import Theorems.hex_ab.hex_93.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_blochVector_apply_0315f63c3f22
import Theorems.hex_46.hex_67.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_norm_sq_complex_two_re_im_52e8c26bca29
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped InnerProductSpace ComplexConjugate Matrix
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace BlochOverlap
theorem _root_.solution : BlochOverlap.Statement := by
  refine ⟨fun e he => ?_, fun e₁ e₂ h₁ h₂ => ?_⟩
  · have hs := norm_sq_complex_two_re_im e
    rw [he] at hs
    obtain ⟨h0, h1, h2⟩ := blochVector_apply e
    have hn : ‖blochVector e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, h0, h1, h2]
      linear_combination (-(1 : ℝ) - ((e 0).re ^ 2 + (e 0).im ^ 2 + (e 1).re ^ 2 + (e 1).im ^ 2)) * hs
    have h0' : 0 ≤ ‖blochVector e‖ := norm_nonneg _
    nlinarith [hn]
  · have hs₁ := norm_sq_complex_two_re_im e₁
    have hs₂ := norm_sq_complex_two_re_im e₂
    rw [h₁] at hs₁
    rw [h₂] at hs₂
    obtain ⟨a0, a1, a2⟩ := blochVector_apply e₁
    obtain ⟨b0, b1, b2⟩ := blochVector_apply e₂
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, a0, a1, a2, b0, b1, b2]
    linear_combination (-(1 : ℝ) / 2) * (((e₂ 0).re ^ 2 + (e₂ 0).im ^ 2 + (e₂ 1).re ^ 2 + (e₂ 1).im ^ 2) * hs₁ + hs₂)
end BlochOverlap
end GroundTheory.Heights₂.Heights.FlagBundles
