-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.countableMeasureSumMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:58:02.626617+00:00
-- url     : https://prove2.me/submissions/01462844-1458-43a0-bd46-6df2b55cf230

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

/-- A countable sum of measurable measure-valued maps is measurable,
including infinite values of the resulting counting measure. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (Q : Nat → Omega → Measure E) (hQ : ∀ n, Measurable (Q n)) :
    Measurable (fun w => Measure.sum (fun n => Q n w)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [Measure.sum_apply _ hA]
  exact Measurable.tsum (fun n => (Measure.measurable_coe hA).comp (hQ n))
