-- Prove2me | solution 1 for GlobalTheory.SW.InvKill.absorb_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:16:39.733986+00:00
-- url     : https://prove2.me/submissions/97a1b604-e217-48d1-93ab-dd6d5e7d46c3

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
import Theorems.hex_3b.hex_fe.Thm_GlobalTheory_SW_InvKill_eval_aeval_lin
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_SW_InvKill_polyDeriv_aeval_lin
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_Jet_polyDeriv_comp_clm
import Theorems.hex_58.hex_74.Thm_GlobalTheory_SW_KernSym_polyDeriv_exp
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
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {ι σ W : Type} [Fintype σ] [DecidableEq σ] [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.SW.InvKill
theorem _root_.solution {K : (σ → ℂ) → ℂ} (hK : Differentiable ℂ K) {Q p : MvPolynomial σ ℂ}
    (hp : ∀ F : (σ → ℂ) → ℂ, Differentiable ℂ F →
      polyDeriv Q (crdDir σ) (fun x => K x * F x) 0 = polyDeriv p (crdDir σ) F 0)
    (S : (σ → ℂ) → σ → ℂ) (S' : (σ → ℂ) →L[ℂ] (σ → ℂ)) (hS : ∀ x y, x ⬝ᵥ S y = S' x ⬝ᵥ y)
    (hQ : ∀ y, eval (S y) Q = eval y Q) (hK' : ∀ x, K (S' x) = K x) (y : σ → ℂ) :
    eval (S y) p = eval y p := by
  have hd (y : σ → ℂ) : Differentiable ℂ fun x : σ → ℂ => cexp (x ⬝ᵥ y) := by
    unfold dotProduct; fun_prop
  have h1 (y : σ → ℂ) : eval y p = polyDeriv Q (crdDir σ) (fun x => K x * cexp (x ⬝ᵥ y)) 0 := by
    rw [hp _ (hd y)]
    have h := KernSym.polyDeriv_exp p (crdDir σ)
      (LinearMap.toContinuousLinearMap ((dotProductBilin ℂ ℂ).flip y)) 1
    simpa using h.symm
  have h2 : aeval (fun v => lin (S' (crdDir σ v))) Q = Q := by
    refine MvPolynomial.funext fun y => ?_
    rw [eval_aeval_lin, ← hQ y]
    simp [← hS]
  have h3 : (fun x => K x * cexp (x ⬝ᵥ S y)) = (fun x => K x * cexp (x ⬝ᵥ y)) ∘ S' := by
    funext x
    simp [hS, hK']
  rw [h1, h1, h3, Jet.polyDeriv_comp_clm _ _ (hK.fun_mul (hd y)), map_zero,
    ← polyDeriv_aeval_lin (hK.fun_mul (hd y))]
  exact congrArg (fun R => polyDeriv R _ _ _) h2
end GlobalTheory.SW.InvKill
