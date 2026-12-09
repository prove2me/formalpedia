-- Prove2me | solution 1 for Noba2021.Bridges.policyRegulatorStieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:19:42.539072+00:00
-- url     : https://prove2.me/submissions/5066cd47-c784-4a70-b875-cb07d30c54c1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    ∃ B : StieltjesFunction ℝ, (∀ t < 0, B t = 0) ∧
      (∀ t : ℝ≥0, B (t : ℝ) = A t) ∧ B.measure = pathMeasure A := by
  classical
  let f := AvramDividend.BailOut.pathExt A
  have hn (t : ℝ) (ht : t < 0) : f t = 0 := if_pos ht
  have hp (t : ℝ) (ht : 0 ≤ t) : f t = A t.toNNReal := if_neg ht.not_gt
  have hm' : Monotone f := by
    intro s t hst
    by_cases ht : t < 0
    · rw [hn t ht,hn s (hst.trans_lt ht)]
    · by_cases hs : s < 0
      · rw [hn s hs,hp t (le_of_not_gt ht)]
        exact h0.trans (hm bot_le)
      · rw [hp s (le_of_not_gt hs),hp t (le_of_not_gt ht)]
        exact hm (Real.toNNReal_mono hst)
  have hc (t : ℝ) : ContinuousWithinAt f (Ici t) t := by
    by_cases ht : t < 0
    · have hEq : f =ᶠ[𝓝[Ici t] t] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs
        exact hn s hs
      exact continuousWithinAt_const.congr_of_eventuallyEq hEq (hn t ht)
    · have h :=
        (hr t.toNNReal).comp (f := Real.toNNReal) (x := t)
          continuous_real_toNNReal.continuousWithinAt (fun _ hs => Real.toNNReal_mono hs)
      exact h.congr (fun s hs => hp s ((le_of_not_gt ht).trans hs)) (hp t (le_of_not_gt ht))
  have he (t : ℝ) : hm'.stieltjesFunction t = f t := by
    rw [hm'.stieltjesFunction_eq, ← hm'.continuousWithinAt_Ioi_iff_rightLim_eq,
      continuousWithinAt_Ioi_iff_Ici]
    exact hc t
  refine ⟨hm'.stieltjesFunction,fun t ht => (he t).trans (hn t ht),?_,?_⟩
  · intro t
    rw [he, hp _ t.coe_nonneg, Real.toNNReal_coe]
  · unfold Noba2021.pathMeasure AvramDividend.BailOut.pathMeasure
    rw [dif_pos hm']
