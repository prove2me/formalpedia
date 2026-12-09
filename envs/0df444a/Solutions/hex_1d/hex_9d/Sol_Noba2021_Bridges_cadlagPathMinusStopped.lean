-- Prove2me | solution 1 for Noba2021.Bridges.cadlagPathMinusStopped
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:09:50.961751+00:00
-- url     : https://prove2.me/submissions/7786a9e9-7f1a-4ca5-b09d-903cb85df4a0

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (s : ℝ≥0) :
    let Z (t : ℝ≥0) := X t-X (min t s)
    IsCadlag Z ∧ Z 0 = 0 ∧
      (∀ t ≤ s, Z t = 0) ∧ (∀ t ≥ s, Z t = X t-X s) := by
  dsimp only
  refine ⟨?_,by rw [min_eq_left (show (0:ℝ≥0) ≤ s from bot_le),sub_self],?_,?_⟩
  · intro t
    have hc : Continuous (fun t : ℝ≥0 => min t s) := continuous_id.min continuous_const
    refine ⟨?_,?_⟩
    · have H : ContinuousWithinAt (fun u : ℝ≥0 => X (min u s)) (Ici t) t :=
        ((hX (min t s)).1).comp (f := fun u : ℝ≥0 => min u s) (g := X)
          hc.continuousWithinAt (fun u hu => mem_Ici.mpr (min_le_min (mem_Ici.mp hu) le_rfl))
      exact (hX t).1.sub H
    · obtain ⟨x,hx⟩ := (hX t).2
      rcases le_or_gt t s with hts|hst
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [min_eq_left ((mem_Iio.mp hu).le.trans hts),sub_self]
      · refine ⟨x-X s, (hx.sub_const _).congr' ?_⟩
        have h : ∀ᶠ u in 𝓝[<] t, u ∈ Ioi s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)
        filter_upwards [h] with u hu
        rw [min_eq_right (mem_Ioi.mp hu).le]
  · intro t ht
    rw [min_eq_left ht,sub_self]
  · intro t ht
    rw [min_eq_right ht]
