-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_mass_path_jointly_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:38:25.682662+00:00
-- url     : https://prove2.me/submissions/98ee4c28-9cb8-447e-ada0-99474c3f4d40

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Metrizable.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (F : Time → Ω → Mass)
    (hF : ∀ t, Measurable (F t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => F s w) (Ici t) t) :
    Measurable (fun z : Time × Ω => F z.1 z.2) := by
  let e := ENNReal.orderIsoUnitIntervalBirational.toHomeomorph
  let G (t : Time) (w : Ω) : ℝ := ((e (F t w) : Set.Icc (0 : ℝ) 1) : ℝ)
  have hc : Continuous (fun x : Mass => ((e x : Set.Icc (0 : ℝ) 1) : ℝ)) :=
    continuous_subtype_val.comp e.continuous
  have hm (t : Time) : Measurable (G t) := hc.measurable.comp (hF t)
  have hr (w : Ω) (t : Time) : ContinuousWithinAt (fun s => G s w) (Ici t) t :=
    hc.continuousAt.comp_continuousWithinAt (hR w t)
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation G hm hr
  have he : Measurable (fun z : Time × Ω => e (F z.1 z.2)) :=
    hJ.subtype_mk (h := fun z => (e (F z.1 z.2)).property)
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using e.symm.continuous.measurable.comp he
