-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.expM_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:33.22385+00:00
-- url     : https://prove2.me/submissions/1d1ddc9b-19eb-4cb0-a0f6-00ff4409f2e7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_88.hex_ce.Thm_GlobalTheory_SW_KernSym_cj_cj
import Theorems.hex_ac.hex_47.Thm_GlobalTheory_SW_KernSym_conjTranspose_eq
import Theorems.hex_bd.hex_b4.Thm_GlobalTheory_SW_KernSym_cj_inv
import Theorems.hex_bf.hex_22.Thm_GlobalTheory_SW_KernSym_imH_conj
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ
namespace GlobalTheory.SW.KernSym
theorem _root_.solution {t : ℝ} (ht : t ≠ 0) {G S x : Mat} (hS : S * S = 1) (hSt : Sᵀ = S)
    (hx : xᵀ * G * cj x = S) :
    expM (-(I * t)) G (-S) x⁻¹ (cj x)⁻¹ = (t : ℂ) • (1 : Mat) := by
  have hd := congrArg det hx
  have hd' := congrArg det hS
  rw [det_mul, det_mul, det_transpose] at hd
  rw [det_mul, det_one] at hd'
  have h0 : x.det * G.det * (cj x).det ≠ 0 := by rw [hd]; exact left_ne_zero_of_mul_eq_one hd'
  have h1 : IsUnit x.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have h1' : IsUnit xᵀ.det := by rwa [det_transpose]
  have h2 : IsUnit (cj x).det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h0)
  have h3 : xᵀ * G = S * (cj x)⁻¹ := by rw [← hx, mul_nonsing_inv_cancel_right _ _ h2]
  have h3' : G * cj x = xᵀ⁻¹ * S := by
    rw [← hx, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h1']
  have hS1 (M : Mat) : S * (S * M) = M := by rw [← Matrix.mul_assoc, hS, Matrix.one_mul]
  have h4 : ((cj x)⁻¹)ᴴ = xᵀ⁻¹ := by rw [conjTranspose_eq, cj_inv, cj_cj, transpose_nonsing_inv]
  have h5 : ptZ (-(I * t)) G (-S) x⁻¹ = ((cj x)⁻¹)ᴴ * ((I * t / 4 : ℂ) • (1 : Mat)) * (cj x)⁻¹ := by
    simp only [ptZ, h4, nonsing_inv_nonsing_inv _ h1, transpose_mul, transpose_neg,
      transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, h3, hSt, hS1,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, neg_div, neg_smul, smul_neg, neg_neg]
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  have h6 : (imH ((I * t / 4 : ℂ) • (1 : Mat)))⁻¹ = (4 / t : ℂ) • (1 : Mat) := by
    apply inv_eq_left_inv
    rw [imH, conjTranspose_smul, conjTranspose_one, ← sub_smul, smul_smul, Matrix.smul_mul,
      Matrix.one_mul, smul_smul]
    convert one_smul ℂ (1 : Mat)
    simp only [star_div₀, star_mul', star_ofNat, Complex.star_def, conj_I, conj_ofReal]
    field_simp
    ring
  have h7 (M : Mat) : xᵀ * (G * (cj x * M)) = S * M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx]
  have h8 : xᵀ * (G * cj x) = S := by rw [← Matrix.mul_assoc, hx]
  rw [expM, h5, imH_conj]
  simp only [Matrix.mul_inv_rev, h4, h6, nonsing_inv_nonsing_inv _ h1, nonsing_inv_nonsing_inv _ h1',
    nonsing_inv_nonsing_inv _ h2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, h7, h8, hS, smul_smul]
  congr 1
  field_simp
  linear_combination (-4 : ℂ) * I_sq
end GlobalTheory.SW.KernSym
