-- Prove2me | solution 1 for GlobalTheory.SW.DblPer.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:50.11416+00:00
-- url     : https://prove2.me/submissions/d0355a98-a0f9-4dd6-94cb-aa3aacb35366

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHnStatement
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Theorems.hex_be.hex_e0.Thm_GlobalTheory_SW_DblPer_det_Gm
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


section
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.DblPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
private theorem ent_ofSL_eq_coe {m : Type} [Fintype m] (A B C : Matrix m m ℂ) (a d : m) :
    (A * B * Cᵀ) a d = A a ⬝ᵥ (B *ᵥ C d) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end GlobalTheory.SW.DblPer
end

set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.DblPer
theorem _root_.solution (x₁ x₂ : Frame X.Ψ r) (τ : X.Ψ) (h₁ : (mat x₁ τ).det ≠ 0) (h₂ : (mat x₂ τ).det ≠ 0) :
    dg X * (aAnti X x₁ x₂ τ * (X.Gm.map τ.1)⁻¹ * (aLin X x₁ x₂ τ)ᵀ) =
      aAnti X x₁ x₂ τ * (X.Gm.map τ.1)⁻¹ * (aLin X x₁ x₂ τ)ᵀ * dg X := by
  have hGu : IsUnit (X.Gm.map τ.1).det := isUnit_iff_ne_zero.mpr (det_Gm X τ.1)
  have hu₁ : IsUnit (mat x₁ τ).det := isUnit_iff_ne_zero.mpr h₁
  have hu₂ : IsUnit (mat x₂ τ).det := isUnit_iff_ne_zero.mpr h₂
  ext a d
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : (a : ℕ) < X.p0 <;> by_cases hd : (d : ℕ) < X.p0
  · rw [show sgn X.p0 a = sgn X.p0 d by simp [sgn, ha, hd]]; ring
  ·
    have hP : (aAnti X x₁ x₂ τ * (X.Gm.map τ.1)⁻¹ * (aLin X x₁ x₂ τ)ᵀ) a d = 0 := by
      rw [ent_ofSL_eq_coe]
      have e1 : aAnti X x₁ x₂ τ a = (fun b => x₁ τ b a) ᵥ* X.Gm.map τ.1 := by
        ext c; simp [aAnti, ha, Matrix.vecMul, dotProduct]
      have e2 : aLin X x₁ x₂ τ d = (mat x₁ τ)⁻¹ d := by
        ext c; simp [aLin, hd]
      rw [e1, e2, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu,
        Matrix.one_mulVec]
      have h0 : ((mat x₁ τ)⁻¹ * mat x₁ τ) d a = 0 := by
        rw [Matrix.nonsing_inv_mul _ hu₁, Matrix.one_apply_ne]
        intro hda; rw [hda] at hd; exact hd ha
      rw [Matrix.mul_apply] at h0
      rw [← h0, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by simp [mat, mul_comm]
    rw [hP]; simp
  ·
    have hP : (aAnti X x₁ x₂ τ * (X.Gm.map τ.1)⁻¹ * (aLin X x₁ x₂ τ)ᵀ) a d = 0 := by
      rw [ent_ofSL_eq_coe]
      have e1 : aAnti X x₁ x₂ τ a = fun c => conj ((mat x₂ τ)⁻¹ a c) := by
        ext c; simp [aAnti, ha]
      have e2 : aLin X x₁ x₂ τ d = X.Gm.map τ.1 *ᵥ fun b => conj (x₂ τ b d) := by
        ext c; simp [aLin, hd, Matrix.mulVec, dotProduct]
      rw [e1, e2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec]
      have h0 : ((mat x₂ τ)⁻¹ * mat x₂ τ) a d = 0 := by
        rw [Matrix.nonsing_inv_mul _ hu₂, Matrix.one_apply_ne]
        intro had; rw [had] at ha; exact ha hd
      rw [Matrix.mul_apply] at h0
      have h0' := congrArg (starRingEnd ℂ) h0
      rw [map_sum, map_zero] at h0'
      rw [← h0', dotProduct]
      exact Finset.sum_congr rfl fun c _ => by simp [mat]
    rw [hP]; simp
  · rw [show sgn X.p0 a = sgn X.p0 d by simp [sgn, ha, hd]]; ring
end GlobalTheory.SW.DblPer
