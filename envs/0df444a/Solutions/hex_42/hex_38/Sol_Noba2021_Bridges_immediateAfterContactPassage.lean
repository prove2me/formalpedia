-- Prove2me | solution 1 for Noba2021.Bridges.immediateAfterContactPassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:05:09.513163+00:00
-- url     : https://prove2.me/submissions/cc42156e-1620-4bbc-8618-6d265d2d6c83

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ) (ha : a ≤ Y s)
    (h : firstAbove (fun t (_ : Unit) => Y (s+t)-Y s) 0 () = 0) :
    firstAbove (fun t (_ : Unit) => Y t) a () ≤ (s:WithTop ℝ≥0) := by
  let T := firstAbove (fun t (_ : Unit) => Y t) a ()
  have hU (r : ℝ≥0) (hr : 0 < r) : T ≤ ((s+r:ℝ≥0):WithTop ℝ≥0) := by
    have hh : firstAbove (fun t (_ : Unit) => Y (s+t)-Y s) 0 () < (r:WithTop ℝ≥0) := by
      rw [h]; exact_mod_cast hr
    change sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ 0 < Y (s+u)-Y s ∧
        t = (u:WithTop ℝ≥0)} < (r:WithTop ℝ≥0) at hh
    obtain ⟨_,⟨u,hu,hYu,rfl⟩,hur⟩ := sInf_lt_iff.mp hh
    have hu' : u < r := WithTop.coe_lt_coe.mp hur
    have ht : 0 < s+u := add_pos_of_nonneg_of_pos (show 0 ≤ s from bot_le) hu
    have hYa : a < Y (s+u) := ha.trans_lt (sub_pos.mp hYu)
    exact (sInf_le (show ((s+u:ℝ≥0):WithTop ℝ≥0) ∈
      {t | ∃ v : ℝ≥0, 0 < v ∧ a < Y v ∧ t = (v:WithTop ℝ≥0)} from
      ⟨s+u,ht,hYa,rfl⟩)).trans (WithTop.coe_le_coe.mpr (add_le_add le_rfl hu'.le))
  have hcont : Tendsto (fun r : ℝ≥0 => ((s+r:ℝ≥0):ℝ≥0∞)) (𝓝[>]0) (𝓝 (s:ℝ≥0∞)) := by
    have hC : Continuous (fun r : ℝ≥0 => ((s+r:ℝ≥0):ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using hC.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi 0)
  apply ge_of_tendsto hcont
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hU r hr
