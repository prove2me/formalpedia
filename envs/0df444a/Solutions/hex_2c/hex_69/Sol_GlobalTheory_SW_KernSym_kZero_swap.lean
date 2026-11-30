-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.kZero_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:56:17.564609+00:00
-- url     : https://prove2.me/submissions/029d6047-2f03-4d23-a10d-0c763febb9b6

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_88.hex_ce.Thm_GlobalTheory_SW_KernSym_cj_cj
import Theorems.hex_84.hex_77.Thm_GlobalTheory_SW_KernSym_det_cj
import Theorems.hex_39.hex_65.Thm_GlobalTheory_SW_KernSym_expM_swap
import Theorems.hex_8f.hex_b5.Thm_GlobalTheory_SW_KernSym_map_Gm_conjTranspose
import Theorems.hex_bc.hex_8a.Thm_GlobalTheory_SW_KernSym_det_map_Gm
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_SW_KernSym_kZero_eq
import Theorems.hex_76.hex_c8.Thm_GlobalTheory_SW_KernSym_cj_sgnM
import Theorems.hex_a3.hex_c3.Thm_GlobalTheory_SW_KernSym_aLin_aAnti_comm
import Theorems.hex_99.hex_26.Thm_GlobalTheory_SW_KernSym_conj_kappa
import Theorems.hex_a6.hex_cc.Thm_GlobalTheory_SW_DblPoint_aLin_swap
import Theorems.hex_01.hex_2b.Thm_GlobalTheory_SW_DblPoint_det_aAnti_ne_zero
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_SW_DblPoint_det_aLin_ne_zero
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
variable {X}
namespace GlobalTheory.SW.KernSym
theorem _root_.solution {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (z w : Fin n → Fin g → ℂ) :
    kZero X idx x₂ x₁ z w = conj (kZero X idx x₁ x₂ (star w) (star z)) := by
  rw [kZero_eq, kZero_eq, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hA : aLin X x₂ x₁ τ = cj (aAnti X x₁ x₂ τ) := DblPoint.aLin_swap X x₁ x₂ τ
  have hB : aAnti X x₂ x₁ τ = cj (aLin X x₁ x₂ τ) := by
    rw [← cj_cj (aAnti X x₂ x₁ τ)]
    exact congrArg cj (DblPoint.aLin_swap X x₂ x₁ τ).symm
  have hM : kM X x₂ x₁ τ = (kM X x₁ x₂ τ)ᴴ := by
    rw [kM, hA, hB]
    exact expM_swap (conj_kappa X τ) (map_Gm_conjTranspose X τ) (cj_sgnM X)
      (by rw [transpose_neg, sgnM, diagonal_transpose]) (det_map_Gm X τ)
      (DblPoint.det_aLin_ne_zero h₁ h₂ τ) (DblPoint.det_aAnti_ne_zero h₁ h₂ τ)
      (aLin_aAnti_comm h₁ h₂ τ)
  have hv (a b : Fin g → ℂ) : mixV X idx τ (star a) (star b) = star (mixV X idx τ a b) := by
    funext c
    simp only [mixV, Pi.star_apply, apply_ite star]
  rw [hM, hA, hB, det_cj, det_cj, map_mul, map_inv₀, map_pow, map_mul, ← Complex.exp_conj, map_mul,
    conj_ofReal, map_sum, mul_comm (conj _) (conj _)]
  congr 3
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.star_apply, hv]
  simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, Complex.star_def, map_sum,
    map_mul, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
end GlobalTheory.SW.KernSym
