-- Prove2me | solution 1 for GlobalTheory.LowestBound.norm_lminor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:49:54.726472+00:00
-- url     : https://prove2.me/submissions/8f2c2f6b-ecf4-4ef7-b9d2-73a4157710f1

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
import Theorems.hex_6b.hex_55.Thm_GlobalTheory_LowestBound_det_rowMix
import Theorems.hex_21.hex_b8.Thm_GlobalTheory_FramePotential_one_le_norm_lminor_sq
import Theorems.hex_38.hex_56.Thm_GlobalTheory_Hadamard_norm_det_le_prod_row
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.LowestBound
namespace GlobalTheory.LowestBound
theorem _root_.solution {r p : ℕ} (h : p ≤ r) (Y : Matrix (Fin r) (Fin r) ℂ)
    (hY : Yᵀ * (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) * Y.map (starRingEnd ℂ) =
      Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) (k : Fin (r + 1)) :
    ‖lminor Y k‖ ≤ ‖lminor Y ⟨p, Nat.lt_succ_of_le h⟩‖ := by
  have h1 := FramePotential.one_le_norm_lminor_sq h Y hY
  have h0 : lminor Y ⟨p, Nat.lt_succ_of_le h⟩ ≠ 0 := by
    intro e; rw [e] at h1; norm_num at h1
  set N := rowMix p Y with hN
  have hNd : N.det = lminor Y ⟨p, Nat.lt_succ_of_le h⟩ := det_rowMix Y ⟨p, Nat.lt_succ_of_le h⟩
  have hu : IsUnit N.det := isUnit_iff_ne_zero.2 (hNd ▸ h0)
  set N' : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun i j => if (i : ℕ) < p then (1 : Matrix (Fin r) (Fin r) ℂ) i j else Y i j with hN'
  have hNN : N'ᴴ * N' = Nᴴ * N := by
    ext a b
    have e := congrFun (congrFun hY b) a
    rw [Matrix.mul_apply] at e
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply] at e
    have e2 : (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) b a =
        ∑ k, (1 : Matrix (Fin r) (Fin r) ℂ) k b * ((sgn p (k : ℕ) : ℝ) : ℂ) *
          conj ((1 : Matrix (Fin r) (Fin r) ℂ) k a) := by
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [Matrix.one_apply_ne hc]) (by simp)]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab]
    rw [e2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [Matrix.mul_apply, Matrix.mul_apply, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < p
    · simp [hN, hN', rowMix, sgn, hk, Matrix.conjTranspose_apply, mul_comm]
    · simp [hN, hN', rowMix, sgn, hk, Matrix.conjTranspose_apply, mul_comm]
      ring
  set U := N' * N⁻¹ with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N'ᴴ, hNN, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, ← conjTranspose_mul,
      Matrix.mul_nonsing_inv _ hu, conjTranspose_one]
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hUU
  have hrow : ∀ i, ∑ j, ‖U i j‖ ^ 2 = 1 := by
    intro i
    have e := congrFun (congrFun hUU' i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj'] at e
    exact_mod_cast e
  have hrow1 : ∀ i, ∑ j, ‖(N * N⁻¹) i j‖ ^ 2 = 1 := by
    intro i
    rw [Matrix.mul_nonsing_inv _ hu,
      Finset.sum_eq_single i (fun c _ hc => by simp [Matrix.one_apply_ne' hc]) (by simp)]
    simp
  have hM : ‖(rowMix k Y * N⁻¹).det‖ ≤ 1 := by
    refine (Hadamard.norm_det_le_prod_row _).trans_eq (Finset.prod_eq_one fun i _ => ?_)
    rw [Real.sqrt_eq_one]
    by_cases hi : ((i : ℕ) < k ↔ (i : ℕ) < p)
    · rw [← hrow1 i]
      simp only [Matrix.mul_apply, hN, rowMix, Matrix.of_apply, hi]
    · rw [← hrow i]
      have hi' : (i : ℕ) < k ↔ ¬ (i : ℕ) < p := by tauto
      simp only [hU, Matrix.mul_apply, hN', rowMix, Matrix.of_apply, hi', ite_not]
  rw [det_mul, det_rowMix, det_nonsing_inv, Ring.inverse_eq_inv', hNd, norm_mul, norm_inv,
    ← div_eq_mul_inv, div_le_one (norm_pos_iff.2 h0)] at hM
  exact hM
end GlobalTheory.LowestBound
