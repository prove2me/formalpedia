-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.immigration_cumulant_continuous_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:18:02.793718+00:00
-- url     : https://prove2.me/submissions/1049df87-63c8-4a23-8516-fe451c0843c1

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (I : Immigration.Parameters) :
    ContinuousAt (Immigration.phi I) 0 := by
  unfold Immigration.phi
  have hDrift : ContinuousAt (fun θ : Time => (I.drift : Mass) * (θ : Mass)) 0 := by
    simp only [← ENNReal.coe_mul]
    exact ENNReal.continuous_coe.continuousAt.comp (continuousAt_const.mul continuousAt_id)
  refine hDrift.add ?_
  have hK (θ : Time) : Measurable (Immigration.kernel θ) := by
    unfold Immigration.kernel
    fun_prop
  have hb : ∀ᶠ θ : Time in nhds 0, ∀ᵐ z ∂I.jumps,
      Immigration.kernel θ z ≤ min (1 : Mass) (z : Mass) := by
    filter_upwards [Iio_mem_nhds (show (0 : Time) < 1 by norm_num)] with θ hθ
    refine Eventually.of_forall fun z => le_min ?_ ?_
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_pos _).le)
    · have hθR : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ.le
      have he := Real.add_one_le_exp (-((θ : ℝ) * (z : ℝ)))
      have hmul : (θ : ℝ) * (z : ℝ) ≤ (z : ℝ) := mul_le_of_le_one_left z.coe_nonneg hθR
      simpa only [Immigration.kernel, ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_le_ofReal (show 1 - Real.exp (-((θ : ℝ) * (z : ℝ))) ≤ (z : ℝ) by linarith))
  exact tendsto_lintegral_filter_of_dominated_convergence (fun z : Time => min (1 : Mass) (z : Mass))
    (Eventually.of_forall hK) hb I.first_order_integrable.ne
    (Eventually.of_forall fun z => (show Continuous (fun θ : Time => Immigration.kernel θ z) by
      unfold Immigration.kernel
      exact ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt.tendsto)
