-- Prove2me | solution 1 for Noba2021.Bridges.cadlagTimeShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:09:14.160058+00:00
-- url     : https://prove2.me/submissions/40ee1478-e90f-40ec-83c2-8965ab9fcc66

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (s : ℝ≥0) :
    let Y (u : ℝ≥0) := X (s+u)-X s
    IsCadlag Y ∧ Y 0 = 0 := by
  dsimp only
  refine ⟨?_,by rw [add_zero,sub_self]⟩
  intro u
  have hadd : Continuous (fun v : ℝ≥0 => s+v) := continuous_const.add continuous_id
  refine ⟨?_,?_⟩
  · exact (((hX (s+u)).1).comp hadd.continuousWithinAt
      (fun v hv => show s+u ≤ s+v from add_le_add le_rfl hv)).sub continuousWithinAt_const
  · obtain ⟨b,hb⟩ := (hX (s+u)).2
    have H : Tendsto (fun v : ℝ≥0 => s+v) (𝓝[<]u) (𝓝[<](s+u)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hadd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact show s+v < s+u from add_lt_add_right (show v < u from hv) s
    exact ⟨b-X s,(hb.comp H).sub tendsto_const_nhds⟩
