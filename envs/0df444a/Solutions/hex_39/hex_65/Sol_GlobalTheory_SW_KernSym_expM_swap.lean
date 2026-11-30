-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.expM_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:00.219413+00:00
-- url     : https://prove2.me/submissions/304d5c4c-9c59-4da2-a7f1-c40cb8934950

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_1b.hex_43.Thm_GlobalTheory_SW_KernSym_cj_mul
import Theorems.hex_62.hex_af.Thm_GlobalTheory_SW_KernSym_cj_transpose
import Theorems.hex_ac.hex_47.Thm_GlobalTheory_SW_KernSym_conjTranspose_eq
import Theorems.hex_bd.hex_b4.Thm_GlobalTheory_SW_KernSym_cj_inv
import Theorems.hex_59.hex_b6.Thm_GlobalTheory_SW_KernSym_imH_neg_conjTranspose
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_SW_KernSym_imH_conjTranspose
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
theorem _root_.solution {κ : ℂ} {G S A B : Mat} (hκ : conj κ = -κ) (hG : Gᴴ = G) (hS : cj S = S)
    (hS' : Sᵀ = S) (hd : G.det ≠ 0) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : A * Gᵀ⁻¹ * Bᵀ * S = S * (A * Gᵀ⁻¹ * Bᵀ)) :
    expM κ G S (cj B) (cj A) = (expM κ G S A B)ᴴ := by
  have uA : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have uB : IsUnit Bᵀ.det := isUnit_iff_ne_zero.2 (by rwa [det_transpose])
  have uG : IsUnit Gᵀ.det := isUnit_iff_ne_zero.2 (by rwa [det_transpose])
  have hG' : cj Gᵀ = G := hG
  have h1 : Bᵀ * S * Bᵀ⁻¹ * Gᵀ = Gᵀ * (A⁻¹ * S * A) := by
    have := congrArg (fun M => Gᵀ * A⁻¹ * M * Bᵀ⁻¹ * Gᵀ) h
    simpa only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ uA,
      mul_nonsing_inv_cancel_left _ _ uG, mul_nonsing_inv_cancel_left _ _ uB,
      nonsing_inv_mul _ uG, Matrix.mul_one] using this
  have h2 := congrArg cj h1
  simp only [cj_mul, cj_inv, hG', hS] at h2
  have h3 : ptZ κ G S (cj B) = -(ptZ κ G S A)ᴴ := by
    simp only [ptZ, conjTranspose_smul, conjTranspose_mul, hG]
    rw [conjTranspose_eq, cj_transpose, transpose_transpose, cj_mul, cj_mul, cj_inv, hS, ← h2,
      ← neg_smul, transpose_mul, transpose_mul, hS', transpose_nonsing_inv, cj_transpose,
      ← Matrix.mul_assoc]
    congr 1
    simp [hκ, neg_div]
  simp only [expM, h3, imH_neg_conjTranspose, conjTranspose_smul, conjTranspose_mul, hG,
    conjTranspose_nonsing_inv, imH_conjTranspose, Matrix.mul_assoc, transpose_nonsing_inv]
  congr 1
  simp [hκ, neg_div]
end GlobalTheory.SW.KernSym
