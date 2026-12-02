-- Prove2me | solution 1 for GlobalTheory.SW.CharLink.thS_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:29:05.05279+00:00
-- url     : https://prove2.me/submissions/480b4480-4e4b-40e0-8567-cb4ec3c73b6f

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Theorems.hex_cc.hex_a9.Thm_GlobalTheory_SW_CharLink_isIntegral_iff_int
import Theorems.hex_96.hex_e1.Thm_GlobalTheory_CanTh_hasSum_prod_thTerm
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_CanTh_mem_thetaDomain
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.CharLink
noncomputable section
variable {n g : ℕ}
namespace GlobalTheory.SW.CharLink
theorem _root_.solution (a b : Fin n → Fin g → ℚ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (ζ : Fin n → Fin g → ℂ) :
    thS (chi a b) τ ζ = ∏ k, Geo.Tor.thetaChar τ (fun i => ((a k i : ℝ) : ℂ))
      (fun i => ((b k i : ℝ) : ℂ)) (ζ k) := by
  have h := CanTh.hasSum_prod_thTerm (τ := fun _ : Fin n => τ)
    (fun _ => CanTh.mem_thetaDomain hτ) (fun k i => (a k i : ℝ)) (fun k i => (b k i : ℝ)) ζ
  rw [← h.tsum_eq, thS]
  let f : (Fin n → Fin g → ℤ) → Matrix (Fin n) (Fin g) ℚ := fun m k i => m k i + a k i
  have hf : Function.Injective f := fun m m' e => by
    funext k i
    have := congrFun (congrFun e k) i
    simp only [f, add_left_inj] at this
    exact_mod_cast this
  rw [← hf.tsum_eq]
  · refine tsum_congr fun m => ?_
    have h1 : ∀ k i, IsIntegral ℤ (f m k i - a k i) := fun k i =>
      (isIntegral_iff_int _).2 ⟨m k i, by simp [f]⟩
    simp only [CanTh.thTerm]
    rw [chi, if_pos h1, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have h2 : ∀ k, ((fun i => (m k i : ℂ)) + fun i => (((a k i : ℚ) : ℝ) : ℂ)) = qv (f m k) :=
      fun k => by funext i; simp [qv, f]
    have h3 : ∀ k, ((f m k ⬝ᵥ b k : ℚ) : ℂ) = qv (f m k) ⬝ᵥ fun i => (((b k i : ℚ) : ℝ) : ℂ) :=
      fun k => by simp [qv, dotProduct]
    simp only [h2, Rat.cast_sum, h3, dotProduct_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro x hx
    have h1 : ∀ k i, IsIntegral ℤ (x k i - a k i) := by
      by_contra h
      exact hx (by simp only [chi, if_neg h, zero_mul])
    choose z hz using fun k i => (isIntegral_iff_int _).1 (h1 k i)
    exact ⟨z, by ext k i; simp [f, hz]⟩
end GlobalTheory.SW.CharLink
