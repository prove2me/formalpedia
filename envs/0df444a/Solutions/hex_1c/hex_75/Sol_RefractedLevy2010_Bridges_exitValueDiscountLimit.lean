-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exitValueDiscountLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:26:38.987962+00:00
-- url     : https://prove2.me/submissions/8541dbfe-5355-4892-a359-f0d3c8327494

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (q : ℝ) (qn : ℕ → ℝ)
    (hqn : ∀ n, 0 ≤ qn n) (hLim : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => exitValue P (qn n) T Set.univ) atTop (𝓝 (exitValue P q T Set.univ)) := by
  unfold exitValue
  simp only [mem_univ,true_and]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun n => (((measurable_const.mul hT.ennreal_toReal).exp).ite
      (measurableSet_lt hT measurable_const) measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun ω => by
      split
      · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hqn n)) ENNReal.toReal_nonneg)
      · simp
  · exact integrable_const 1
  · exact Eventually.of_forall fun ω => by
      by_cases H : T ω < ⊤
      · simpa only [if_pos H] using (hLim.neg.mul_const (T ω).toReal).rexp
      · simp [H]
