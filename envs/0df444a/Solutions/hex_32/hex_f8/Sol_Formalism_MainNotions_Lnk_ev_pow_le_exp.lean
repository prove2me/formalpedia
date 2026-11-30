-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.ev_pow_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:17:40.297949+00:00
-- url     : https://prove2.me/submissions/6579074c-f1e5-426c-85a2-43e3ff6392f3

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (c δ A : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ x0 : ℝ, ∀ x ≥ x0, 1 ≤ x → x ^ A ≤ Real.exp (c * x ^ δ) := by
  set M : ℝ := 2 * |A| / (δ * c) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M ^ (2 / δ), fun x hx h1 => ?_⟩
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg h1
  have hlog : Real.log x ≤ x ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hx0.le (by positivity)
  have hMx : M ≤ x ^ (δ / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hx (by positivity : 0 ≤ δ / 2)
    rw [← Real.rpow_mul hM0, show 2 / δ * (δ / 2) = 1 by field_simp, Real.rpow_one] at h
    exact h
  have hy : 0 < x ^ (δ / 2) := Real.rpow_pos_of_pos hx0 _
  have hsq : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h1' : Real.log x * A ≤ |A| * (x ^ (δ / 2) / (δ / 2)) := by
    calc Real.log x * A ≤ Real.log x * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hlog0
      _ = |A| * Real.log x := mul_comm _ _
      _ ≤ |A| * (x ^ (δ / 2) / (δ / 2)) := mul_le_mul_of_nonneg_left hlog (abs_nonneg A)
  have h2' : |A| * (x ^ (δ / 2) / (δ / 2)) = c * (M * x ^ (δ / 2)) := by
    rw [hM]; field_simp
  have h3' : c * (M * x ^ (δ / 2)) ≤ c * x ^ δ := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMx hy.le) hc.le
  linarith
end Formalism.MainNotions.Lnk
