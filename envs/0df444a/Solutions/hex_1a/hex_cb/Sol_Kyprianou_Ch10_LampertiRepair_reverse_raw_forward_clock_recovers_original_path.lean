-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_raw_forward_clock_recovers_original_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:55.463119+00:00
-- url     : https://prove2.me/submissions/c96be31a-0f68-4ad8-ae04-88767f788828

import Theorems.hex_e2.hex_b3.Thm_Kyprianou_Ch10_Bridges_finite_positive_integrated_clock_inverse
import Theorems.hex_b3.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_clock_continuous_before_integrability_horizon
import Theorems.hex_d4.hex_f6.Thm_Kyprianou_Ch10_LampertiRepair_mutual_clock_from_continuous_physical_inverse
import Theorems.hex_dd.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_double_clock_recovers_physical_time
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    (X : Time → ℝ) (hX : Measurable X) (hNon : ∀ t, 0 ≤ X t)
    (hFin : ∀ t, Clock.reciprocal (fun s (_ : Unit) => X s) () t ≠ ⊤)
    (t : Time) :
    let A := Clock.reciprocal (fun s (_ : Unit) => X s) ()
    let Y (u : Time) (_ : Unit) := ENNReal.ofReal (X (Clock.inverse A (u : Mass)).toNNReal)
    let φ := Clock.inverse (Clock.occupation Y ()) (t : Mass)
    φ ≠ ⊤ ∧ Y φ.toNNReal () = ENNReal.ofReal (X t) := by
  let A := Clock.reciprocal (fun s (_ : Unit) => X s) ()
  let Y (u : Time) (_ : Unit) := ENNReal.ofReal (X (Clock.inverse A (u : Mass)).toNNReal)
  let C := Clock.occupation Y ()
  let f (s : ℝ) := Clock.positiveReciprocal (X s.toNNReal)
  have hf : Measurable f := by
    have H := hX.comp measurable_real_toNNReal
    exact Measurable.ite (measurableSet_lt measurable_const H)
      (ENNReal.measurable_ofReal.comp H.inv) measurable_const
  have hRight (t : Time) : ContinuousWithinAt A (Ici t) t :=
    (Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon f hf t (t+1) (lt_add_one _) (hFin (t+1))).continuousWithinAt
  have hCM : Monotone C := fun _ _ hab =>
    lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab))
  have hRec (t : Time) : C (A t).toNNReal = (t : Mass) := Kyprianou.Ch10.LampertiRepair.reciprocal_double_clock_recovers_physical_time X hX t (hFin t)
  have hφ : Clock.inverse C (t : Mass) = A t :=
    Kyprianou.Ch10.LampertiRepair.mutual_clock_from_continuous_physical_inverse A C hFin hRight hCM hRec t
  have hInv : Clock.inverse A (A t) = (t : Mass) := by
    refine Kyprianou.Ch10.Bridges.finite_positive_integrated_clock_inverse f hf t (t+1) (lt_add_one _) (hFin (t+1)) ?_
    intro r _
    dsimp [f,Clock.positiveReciprocal]
    split_ifs with hp
    · exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)
    · simp
  change Clock.inverse C (t : Mass) ≠ ⊤ ∧
    Y (Clock.inverse C (t : Mass)).toNNReal () = ENNReal.ofReal (X t)
  rw [hφ]
  refine ⟨hFin t,?_⟩
  change ENNReal.ofReal (X (Clock.inverse A ((A t).toNNReal : Mass)).toNNReal) = _
  have hCast : ((A t).toNNReal : Mass) = A t := ENNReal.coe_toNNReal (hFin t)
  rw [hCast,hInv,ENNReal.toNNReal_coe]
