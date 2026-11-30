-- Prove2me | solution 1 for GlobalTheory.SW.Slab.exists_bound_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:23:18.744859+00:00
-- url     : https://prove2.me/submissions/01a8917e-e8ab-494b-bb9d-8eaea502b045

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_bd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameChartMeasure
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Slab
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.Slab
namespace _root_.GlobalTheory.SW.Slab
theorem _root_.solution {r : ℕ} (d : Fin r → ℂ) (hd : ∀ a, ‖d a‖ = 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Matrix (Fin r) (Fin r) ℂ, b.BlockTriangular id → (∀ a, b a a ≠ 0) →
      (∀ a, ‖(b a a)⁻¹‖ ≤ 2) →
      (∀ a c, ‖(bᵀ * Matrix.diagonal d * b.map (starRingEnd ℂ)) a c‖ ≤ 2) →
      ∀ k : Fin r, (k : ℕ) < m → ∀ c, ‖b k c‖ ≤ C := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun b _ _ _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨2 * (2 + r * C ^ 2), by positivity, ?_⟩
    intro b hb hdiag hinv hM k hk c
    have hrow : ∀ j : Fin r, j < k → ∀ c, ‖b j c‖ ≤ C := fun j hj c' =>
      hC b hb hdiag hinv hM j (by have := Fin.lt_iff_val_lt_val.mp hj; omega) c'
    set f : Fin r → ℂ := fun j => b j k * d j * conj (b j c) with hf
    have hentry : (bᵀ * Matrix.diagonal d * b.map (starRingEnd ℂ)) k c = ∑ j, f j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, f]
    have hzero : ∀ j, k < j → f j = 0 := fun j hj => by
      simp [f, hb hj]
    have hsplit : ∑ j, f j = (∑ j ∈ Finset.univ.filter (· < k), f j) + f k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
      congr 1
      rw [Finset.sum_eq_single_of_mem k (by simp)]
      intro j hj hjk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact hzero j (lt_of_le_of_ne hj (Ne.symm hjk))
    have hfk : ‖f k‖ = ‖b k k‖ * ‖b k c‖ := by
      simp [f, norm_mul, hd]
    have hsum : ‖∑ j ∈ Finset.univ.filter (· < k), f j‖ ≤ r * C ^ 2 := by
      calc ‖∑ j ∈ Finset.univ.filter (· < k), f j‖
          ≤ ∑ j ∈ Finset.univ.filter (· < k), ‖f j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (· < k), C ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [f, norm_mul, hd, mul_one, RCLike.norm_conj]
          rw [sq]
          exact mul_le_mul (hrow j hj k) (hrow j hj c) (norm_nonneg _) hC0
        _ = (Finset.univ.filter (· < k)).card * C ^ 2 := by simp
        _ ≤ r * C ^ 2 := by
          gcongr
          exact (Finset.card_filter_le _ _).trans (by simp)
    have hfk_le : ‖b k k‖ * ‖b k c‖ ≤ 2 + r * C ^ 2 := by
      rw [← hfk]
      have : f k = (bᵀ * Matrix.diagonal d * b.map (starRingEnd ℂ)) k c -
          ∑ j ∈ Finset.univ.filter (· < k), f j := by
        rw [hentry, hsplit]; ring
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (hM k c) hsum)
    have hkk : ‖(b k k)⁻¹‖ * ‖b k k‖ = 1 := by
      rw [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hdiag k))]
    calc ‖b k c‖ = ‖(b k k)⁻¹‖ * (‖b k k‖ * ‖b k c‖) := by rw [← mul_assoc, hkk, one_mul]
      _ ≤ 2 * (2 + r * C ^ 2) :=
        mul_le_mul (hinv k) hfk_le (by positivity) (by norm_num)
end _root_.GlobalTheory.SW.Slab
end GlobalTheory.SW.Slab
