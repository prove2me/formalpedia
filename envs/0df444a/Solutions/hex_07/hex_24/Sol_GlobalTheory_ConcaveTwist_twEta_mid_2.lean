-- Prove2me | solution 2 for GlobalTheory.ConcaveTwist.twEta_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:04:19.200021+00:00
-- url     : https://prove2.me/submissions/28d69304-282b-4c87-b844-8c8938e8b1d7

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_e9.hex_f9.Thm_GlobalTheory_ConcaveTwist_logistic_pos
import Theorems.hex_86.hex_df.Thm_GlobalTheory_ConcaveTwist_twistMap_add_mul
import Theorems.hex_f9.hex_07.Thm_GlobalTheory_ConcaveTwist_logistic_lt_one
import Theorems.hex_1c.hex_4a.Thm_GlobalTheory_ConcaveTwist_twV_ge_T_sub_two
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.ConcaveTwist
namespace GlobalTheory.ConcaveTwist
theorem _root_.solution (T y : ℝ) (hT : 2 ≤ T) (h1 : T - 1 ≤ y) (h2 : y ≤ T + 1) :
    3 / 16 ≤ -twEta2 T y ∧ T ≤ twEta T y := by
  have hv := twV_ge_T_sub_two T y h1 h2
  have hv0 : 0 ≤ twV T y := by linarith
  have hp0 := logistic_pos T y
  have hp1 := logistic_lt_one T y
  have hpw := twistMap_add_mul T y
  set v := twV T y with hvdef
  set p := twP T y with hpdef
  set q := Real.exp (y - T) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hq3 : q ≤ 3 := by
    have : q ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hqe : 1 ≤ q * Real.exp 1 := by
    rw [hq, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hq13 : 1 / 3 ≤ q := by nlinarith
  have hw : 0 < 1 + v := by linarith
  set r := (1 + v)⁻¹ with hrdef
  have hr0 : 0 < r := inv_pos.mpr hw
  have hr2 : ((1 + v) ^ 2)⁻¹ = r ^ 2 := by rw [inv_pow]
  have hη2 : -twEta2 T y = p * (1 - p) * (1 + r) + p ^ 2 * r ^ 2 := by
    unfold twEta2; rw [← hvdef, ← hpdef, hr2]; ring
  have h1p : 1 - p = q * p := by linear_combination (-1 : ℝ) * hpw
  have hpw2 : ((1 + q) * p) ^ 2 = 1 := by rw [hpw]; norm_num
  have e : q * p ^ 2 * 16 - 3 = p ^ 2 * (3 * q - 1) * (3 - q) := by
    linear_combination 3 * hpw2
  have hmain : 3 / 16 ≤ p * (1 - p) := by
    rw [h1p]
    have : 0 ≤ p ^ 2 * (3 * q - 1) * (3 - q) := by
      have a : 0 ≤ 3 * q - 1 := by linarith
      have b : 0 ≤ 3 - q := by linarith
      positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hη2]
    have : 0 ≤ p * (1 - p) * r := by have := sub_pos.mpr hp1; positivity
    nlinarith [sq_nonneg (p * r)]
  · have hlog0 : 0 ≤ Real.log (1 + v) := Real.log_nonneg (by linarith)
    show T ≤ 2 + v + Real.log (1 + v)
    linarith
end GlobalTheory.ConcaveTwist
