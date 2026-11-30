-- Prove2me | solution 1 for GlobalTheory.InterpCurv.logisticFactor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:26.95455+00:00
-- url     : https://prove2.me/submissions/3d806265-aaef-48b6-b77e-6a469047de89

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormulaStatement
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBoundsStatement
import Definitions.hex_cc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBoundsStatement
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution {Cμ κ L u : ℝ} (hC : 0 ≤ Cμ) (hκ : 2 * Cμ + 2 < κ) (hL : 0 < L)
    (h2 : 2 * L ≤ u) (hu : 1 ≤ u) :
    logisticFactor κ L u ≤ Real.exp (-Cμ * u) ∧ logisticFactor κ L u ≤ 1 / 2 := by
  have hx : Cμ * u + 1 ≤ κ * (u - L) := by nlinarith
  have h1 : logisticFactor κ L u ≤ Real.exp (-(κ * (u - L))) := by
    rw [logisticFactor, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (κ * (u - L))])
  have h3 : Real.exp (-(κ * (u - L))) ≤ Real.exp (-Cμ * u + -1) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [Real.exp_add] at h3
  have h5 : Real.exp (-Cμ * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h6 := Real.exp_pos (-Cμ * u)
  have h7 := Real.exp_pos (-1 : ℝ)
  refine ⟨h1.trans (h3.trans ?_), h1.trans (h3.trans ?_)⟩
  · exact mul_le_of_le_one_right h6.le (h4.trans (by norm_num))
  · calc Real.exp (-Cμ * u) * Real.exp (-1) ≤ 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right h5 h7.le
      _ ≤ 1 / 2 := by rw [one_mul]; exact h4
end GlobalTheory.InterpCurv
