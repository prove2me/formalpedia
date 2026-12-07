-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reverse_first_high_time_eq_population_exit_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:50:36.23229+00:00
-- url     : https://prove2.me/submissions/6b016e2a-3f56-47be-b5fc-25c7107ce9b2

import Theorems.hex_2b.hex_ef.Thm_Kyprianou_Ch10_ProgenyClock_reverse_recovery_at_positive_finite_mass
import Theorems.hex_d4.hex_a5.Thm_Kyprianou_Ch10_ProgenyClock_finite_first_high_clock_level_is_image_infimum
import Theorems.hex_4b.hex_7c.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_equals_occupation_at_finite_time
import Theorems.hex_4c.hex_38.Thm_Kyprianou_Ch10_ProgenyClock_reverse_high_observation_is_after_population_exit_clock
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a τ : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hτ : upcross Y a w = (τ : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hClockRight : ContinuousWithinAt (Clock.occupation Y.process w) (Ici τ) τ)
    (hApproach : sInf ((fun t : Time => (t : Mass)) '' {t : Time |
      (a : Mass) < Y.process t w ∧ Y.process t w < ⊤ ∧ Clock.occupation Y.process w t < ⊤}) =
      (τ : Mass)) :
    sInf ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, lampertiReverse Y w u = some v ∧ (a : ℝ) < v}) =
      stoppedProgenyV3 Y w (upcross Y a w) := by
  let A := Clock.occupation Y.process w
  let S : Set Time := {t | (a : Mass) < Y.process t w ∧ Y.process t w < ⊤ ∧ A t < ⊤}
  let U : Set Mass := (fun u : Time => (u : Mass)) '' {u : Time |
    ∃ v : ℝ, lampertiReverse Y w u = some v ∧ (a : ℝ) < v}
  change sInf U = _
  apply le_antisymm
  · have hM : Monotone A := fun _ _ hle =>
      lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hle))
    have hImage : A '' S ⊆ U := by
      rintro _ ⟨t,ht,rfl⟩
      rcases ht with ⟨hHeight,hFinite,hA⟩
      refine ⟨(A t).toNNReal,⟨(Y.process t w).toReal,?_,?_⟩,ENNReal.coe_toNNReal hA.ne⟩
      · exact Kyprianou.Ch10.ProgenyClock.reverse_recovery_at_positive_finite_mass Y w t hPath (hRight t)
          (zero_le.trans_lt hHeight) hFinite hA
      · exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hFinite.ne).mpr hHeight
    calc
      sInf U ≤ sInf (A '' S) := sInf_le_sInf hImage
      _ = A τ := Kyprianou.Ch10.ProgenyClock.finite_first_high_clock_level_is_image_infimum A S τ hApproach hM hClockRight
      _ = _ := by
        rw [hτ]
        exact (Kyprianou.Ch10.ProgenyClock.stopped_progeny_equals_occupation_at_finite_time Y w τ).symm
  · apply le_sInf
    rintro _ ⟨u,⟨v,hv,ha⟩,rfl⟩
    exact (Kyprianou.Ch10.ProgenyClock.reverse_high_observation_is_after_population_exit_clock Y w a u v hStart hv ha).2

