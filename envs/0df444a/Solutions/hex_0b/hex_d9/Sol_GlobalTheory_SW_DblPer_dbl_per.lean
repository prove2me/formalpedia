-- Prove2me | solution 1 for GlobalTheory.SW.DblPer.dbl_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:18.466374+00:00
-- url     : https://prove2.me/submissions/58c7fd9c-ef46-4a02-9af4-b997c9e9dab7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHnStatement
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Theorems.hex_e5.hex_1a.Thm_GlobalTheory_SW_DblPer_transport
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_SW_DblPer_kappa_ne
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_SW_DblPer_conj_kappa
import Theorems.hex_e0.hex_d6.Thm_GlobalTheory_SW_DblPer_conj_Gm
import Theorems.hex_be.hex_e0.Thm_GlobalTheory_SW_DblPer_det_Gm
import Theorems.hex_30.hex_ee.Thm_GlobalTheory_SW_DblPer_comm
import Theorems.hex_2f.hex_a3.Thm_GlobalTheory_SW_DblPer_lin_coord
import Theorems.hex_6a.hex_ff.Thm_GlobalTheory_SW_DblPer_anti_coord
import Theorems.hex_6c.hex_59.Thm_GlobalTheory_SW_DblPer_cols
import Theorems.hex_ec.hex_f4.Thm_GlobalTheory_SW_DblPer_ccT_dblT
import Theorems.hex_4f.hex_72.Thm_GlobalTheory_T_dblZ_mem_Hn_and_det_ne_zero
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.DblPer
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, ∀ y₁ y₂ : Matrix (Fin n) (Fin r) E, (∀ τ, dblz' X idx x₁ x₂ (fun k => per X x₁ (y₁ k) ∘ idx) (fun k i => conj (per X x₂ (y₂ k) (idx i))) τ = ((Matrix.fromCols y₁ y₂ * dblT X).toCols₂).map τ.1 + ((Matrix.fromCols y₁ y₂ * dblT X).toCols₁).map τ.1 * dblZ X x₁ x₂ τ) ∧ (∀ τ, dblz X idx x₁ x₂ (fun k => per X x₁ (y₁ k) ∘ idx) (fun k i => conj (per X x₂ (y₂ k) (idx i))) τ = (((Matrix.fromCols y₁ y₂ * dblT X).toCols₂).map τ.1).map conj + (((Matrix.fromCols y₁ y₂ * dblT X).toCols₁).map τ.1).map conj * (dblZ X x₁ x₂ τ)ᵀ) ∧ IsUnit (dblT X).det ∧ dblT X * Matrix.J (Fin r) E * ccT (dblT X) = (X.κ0 / 2) • Matrix.fromBlocks X.Gm 0 0 (-X.Gm) := by
  intro E _ _ _ r X g bas idx n _ _ x₁ hx₁ x₂ hx₂ y₁ y₂
  have hI := GlobalTheory.T.dblZ_mem_Hn_and_det_ne_zero E r X x₁ hx₁ x₂ hx₂
  have hm₁ : ∀ τ, (mat x₁ τ).det ≠ 0 := fun τ => (hx₁ τ).1
  have hm₂ : ∀ τ, (mat x₂ τ).det ≠ 0 := fun τ => (hx₂ τ).1

  have hD4 : dblT X * Matrix.J (Fin r) E * ccT (dblT X) =
      (X.κ0 / 2) • Matrix.fromBlocks X.Gm 0 0 (-X.Gm) := by
    rw [ccT_dblT, dblT, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul]
    congr 1 <;> ext i j <;> simp <;> ring
  have hC : IsUnit (dblT X).det := by
    have h := congrArg Matrix.det hD4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_fromBlocks_zero₂₁] at h
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0] at h
    simp [kappa_ne X, X.Gm_det, Matrix.det_neg] at h
  refine ⟨fun τ => ?_, fun τ => ?_, hC, hD4⟩
  · have hL : IsUnit (aLin X x₁ x₂ τ).det := isUnit_iff_ne_zero.mpr (hI.2.2 τ).1
    rw [cols X y₁ y₂, Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols]
    ext k j
    simp only [dblz', Matrix.of_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rw [lin_coord X x₁ x₂ τ (y₁ k) (y₂ k), Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec,
      Matrix.add_apply, Matrix.mul_apply_eq_vecMul]
    have h1 : ((y₁ - y₂).map τ.1) k = Data.emb τ.1 (y₁ k) - Data.emb τ.1 (y₂ k) := by
      ext i; simp [Data.emb]
    have h2 : (((X.κ0 / 4) • ((y₁ + y₂) * X.Gm)).map τ.1) k j =
        τ.1 X.κ0 / 4 * ((Data.emb τ.1 (y₁ k) + Data.emb τ.1 (y₂ k)) ᵥ* X.Gm.map τ.1) j := by
      have h4 : τ.1 (4 : E) = 4 := map_ofNat τ.1 4
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Data.emb, map_sum, Finset.mul_sum,
        add_mul, h4]
    rw [h1, h2, dblZ]
    simp only [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
      Matrix.smul_vecMul, Matrix.add_vecMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Matrix.mul_assoc]
    ring
  · have hL : (aLin X x₁ x₂ τ).det ≠ 0 := (hI.2.2 τ).1
    have hA : IsUnit (aAnti X x₁ x₂ τ).det := isUnit_iff_ne_zero.mpr (hI.2.2 τ).2.1
    have htr := transport (aLin X x₁ x₂ τ) (aAnti X x₁ x₂ τ) (X.Gm.map τ.1) (dg X) hL
      (hI.2.2 τ).2.1 (det_Gm X τ.1) (Matrix.diagonal_transpose _)
      (comm X x₁ x₂ τ (hm₁ τ) (hm₂ τ))
    rw [cols X y₁ y₂, Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols]
    ext k j
    simp only [dblz, Matrix.of_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rw [anti_coord X x₁ x₂ τ (y₁ k) (y₂ k), Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.add_apply, Matrix.mul_apply_eq_vecMul]
    have h1 : (((y₁ - y₂).map τ.1).map (starRingEnd ℂ)) k =
        star (Data.emb τ.1 (y₁ k)) - star (Data.emb τ.1 (y₂ k)) := by
      ext i; simp [Data.emb]
    have h2 : ((((X.κ0 / 4) • ((y₁ + y₂) * X.Gm)).map τ.1).map (starRingEnd ℂ)) k j =
        -(τ.1 X.κ0 / 4) *
          (X.Gm.map τ.1 *ᵥ (star (Data.emb τ.1 (y₁ k)) + star (Data.emb τ.1 (y₂ k)))) j := by
      have hk := conj_kappa X τ.1
      have hG := conj_Gm X τ.1
      have h4 : τ.1 (4 : E) = 4 := map_ofNat τ.1 4
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
        smul_eq_mul, map_mul, map_div₀, map_sum, map_add, h4, hk, hG, Matrix.mulVec, dotProduct,
        Pi.add_apply, Pi.star_apply, Data.emb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Complex.star_def, map_ofNat]
      ring
    have htr' : ((aLin X x₁ x₂ τ)⁻¹ * Matrix.diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) *
        aLin X x₁ x₂ τ)ᵀ * X.Gm.map τ.1 =
        X.Gm.map τ.1 * (aAnti X x₁ x₂ τ)⁻¹ * dg X * aAnti X x₁ x₂ τ := htr.symm
    rw [h1, h2, dblZ, Matrix.vecMul_transpose, htr']
    simp only [Matrix.smul_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.mul_assoc]
    ring
end GlobalTheory.SW.DblPer
