-- Prove2me | solution 1 for Noba2021.Bridges.immediateSignedPathEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:05:09.480058+00:00
-- url     : https://prove2.me/submissions/6f2847e7-5614-44f3-af62-26df9faddbe3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ E : Set (ℝ≥0 → ℝ), MeasurableSet E ∧
      ∀ Y : ℝ≥0 → ℝ,
      (∀ t, ContinuousWithinAt Y (Ici t) t) →
      (Y ∈ E ↔ firstAbove (fun t (_ : Unit) => Y t) 0 () = 0 ∧
        firstBelow (fun t (_ : Unit) => Y t) 0 () = 0) := by
  let G (p : ℝ≥0 → ℝ) :=
    ∀ r : ℚ, 0 < Real.toNNReal r → ∃ q : ℚ, 0 < Real.toNNReal q ∧
      Real.toNNReal q < Real.toNNReal r ∧ 0 < p (Real.toNNReal q)
  let E := {p : ℝ≥0 → ℝ | G p ∧ G (fun t => -p t)}
  have hm (v : ℝ) : MeasurableSet {p : ℝ≥0 → ℝ | G (fun t => v*p t)} := by
    have H : {p : ℝ≥0 → ℝ | G (fun t => v*p t)} =
        ⋂ r : ℚ, ⋃ q : ℚ, {p : ℝ≥0 → ℝ | 0 < Real.toNNReal r →
          0 < Real.toNNReal q ∧ Real.toNNReal q < Real.toNNReal r ∧
            0 < v*p (Real.toNNReal q)} := by
      ext p
      simp only [mem_setOf_eq,mem_iInter,mem_iUnion,G]
      constructor
      · intro h r
        by_cases hr : 0 < Real.toNNReal (r:ℝ)
        · exact (h r hr).imp (fun _ hw _ => hw)
        · exact ⟨0,fun h => (hr h).elim⟩
      · intro h r hr
        exact (h r).imp (fun _ hw => hw hr)
    rw [H]
    apply MeasurableSet.iInter
    intro r
    apply MeasurableSet.iUnion
    intro q
    by_cases hr : 0 < Real.toNNReal (r:ℝ)
    · simp only [hr,true_implies]
      exact MeasurableSet.inter (MeasurableSet.const _)
        ((MeasurableSet.const _).inter (measurableSet_lt measurable_const
          (measurable_const.mul (measurable_pi_apply _))))
    · simp [hr]
  have hp : MeasurableSet {p : ℝ≥0 → ℝ | G p} := by
    convert hm 1 using 1
    ext p
    simp only [mem_setOf_eq,one_mul]
  have hn : MeasurableSet {p : ℝ≥0 → ℝ | G (fun t => -p t)} := by
    convert hm (-1) using 1
    ext p
    simp only [mem_setOf_eq,neg_one_mul]
  have hE : MeasurableSet E := hp.inter hn
  have he (Y : ℝ≥0 → ℝ) (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
      G Y ↔ firstAbove (fun t (_ : Unit) => Y t) 0 () = 0 := by
    let T := firstAbove (fun t (_ : Unit) => Y t) 0 ()
    have hq (r : ℚ) : T < (Real.toNNReal r : WithTop ℝ≥0) ↔
        ∃ q : ℚ, 0 < Real.toNNReal q ∧ Real.toNNReal q < Real.toNNReal r ∧
          0 < Y (Real.toNNReal q) := by
      simpa only [WithTop.coe_lt_coe] using
        Noba2021.Bridges.rationalStrictCrossing Y 0 (Real.toNNReal r) hR
    constructor
    · intro h
      by_contra ht
      have hh : (0:WithTop ℝ≥0) < T := bot_lt_iff_ne_bot.mpr ht
      obtain ⟨s,hs0,hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s:WithTop ℝ≥0) ≤ T := by
        cases hT : T with
        | top => exact ⟨1,by norm_num,le_top⟩
        | coe s =>
          have hv : (0:WithTop ℝ≥0) < (s:WithTop ℝ≥0) := by simpa [hT] using hh
          exact ⟨s,WithTop.coe_lt_coe.mp hv,le_rfl⟩
      have hsr : 0 < (s:ℝ) := s.coe_pos.mpr hs0
      obtain ⟨r,hr₀,hr₁⟩ := exists_rat_btwn hsr
      have hrr : Real.toNNReal r < s := by
        exact_mod_cast (show (Real.toNNReal r : ℝ) < (s:ℝ) by rwa [Real.coe_toNNReal _ hr₀.le])
      exact ((hq r).mpr (h r (Real.toNNReal_pos.mpr hr₀))).not_ge
        ((WithTop.coe_le_coe.mpr hrr.le).trans hs)
    · intro ht r hr
      apply (hq r).mp
      rw [show T = 0 from ht]
      exact_mod_cast hr
  refine ⟨E,hE,fun Y hR => ?_⟩
  have hn : firstAbove (fun t (_ : Unit) => -Y t) 0 () =
      firstBelow (fun t (_ : Unit) => Y t) 0 () := by
    unfold firstAbove firstBelow
    congr 1
    ext t
    simp only [mem_setOf_eq,neg_pos]
  change G Y ∧ G (fun t => -Y t) ↔ _
  rw [he Y hR,he (fun t => -Y t) (fun t => (hR t).neg),hn]
