-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_BO_fPre_lt_RegCI
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:36.826759+00:00
-- url     : https://prove2.me/submissions/59ad2a61-dfaa-4d3c-b8ea-7d11f4bc8550

import Mathlib
import Theorems.hex_8a.hex_f3.Thm_PriorAgnosticAgg_minimax_CI_BO
import Theorems.hex_2c.hex_0c.Thm_PriorAgnosticAgg_theorem_3_4

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma golden_lt_31_1326 : (5 * Real.sqrt 5 - 11) / 8 < (31 / 1326 : ℝ) := by
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

theorem RegCI_BO_fPre_lt_RegCI (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) :
    Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered) < RegCI.{u} f := by
  rw [minimax_CI_BO.{u}.2]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr golden_lt_31_1326)
    (le_trans theorem_3_4.{u} (iInf_le (fun g : {g : ℝ → ℝ → ℝ // IsAggFn g} => RegCI.{u} g.1) ⟨f, hf⟩))

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) :
    Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered) < RegCI.{u} f :=
  PriorAgnosticAgg.RegCI_BO_fPre_lt_RegCI f hf
