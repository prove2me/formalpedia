-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_converges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:53:52.823466+00:00
-- url     : https://prove2.me/submissions/84e33eb1-2af8-4738-b11c-7e69157e1055

import Theorems.hex_06.hex_69.Thm_Kyprianou_Ch10_LampertiRepair_clamped_positive_time_right_continuous
import Theorems.hex_c6.hex_b4.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_right_history_martingale_converges
import Theorems.hex_45.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_bounded_samples_clamped_history_has_martingale_law
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

universe u

theorem solution
    {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ᵐ w ∂P, ∀ t : Time, (t : Mass) ≤ θ w → ‖M t w‖ ≤ C) :
    ∀ᵐ w ∂P, ∃ l : ℝ, Tendsto (fun t : Time => M (min (t : Mass) (θ w)).toNNReal w)
      atTop (𝓝 l) := by
  obtain ⟨W,hW,hI,hEq,hPast⟩ := Kyprianou.Ch10.LampertiRepair.bounded_samples_clamped_history_has_martingale_law P F M hM hR θ hθ
  have hWR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => W s w) (Ici t) t := by
    filter_upwards [hR,hEq] with w hw he
    intro t
    rw [show (fun s => W s w) = fun s : Time => M (min (s : Mass) (θ w)).toNNReal w from funext he]
    exact Kyprianou.Ch10.LampertiRepair.clamped_positive_time_right_continuous (fun s => M s w) hw (θ w) t
  have hWB : ∀ᵐ w ∂P, ∀ t : Time, ‖W t w‖ ≤ C := by
    filter_upwards [hBound,hEq] with w hw he
    intro t
    rw [he t]
    apply hw
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    exact min_le_right _ _
  filter_upwards [Kyprianou.Ch10.LampertiRepair.uniformly_bounded_right_history_martingale_converges P F W hW hI hPast hWR C hC hWB, hEq] with w hw he
  obtain ⟨l,hl⟩ := hw
  exact ⟨l, (show (fun t => W t w) = fun t : Time => M (min (t : Mass) (θ w)).toNNReal w from funext he) ▸ hl⟩
