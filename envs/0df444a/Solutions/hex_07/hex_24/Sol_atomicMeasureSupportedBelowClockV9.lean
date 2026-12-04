-- Prove2me | solution 1 for atomicMeasureSupportedBelowClockV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:19:44.634789+00:00
-- url     : https://prove2.me/submissions/8ec03e6b-92fd-4c46-b71b-d143b4430cd9

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {E : Type} [MeasurableSpace E]
    (N : Measure (NNReal × E)) (A : Set (NNReal × E)) (L : WithTop NNReal)
    (h : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (hs : ∀ a ∈ A, (a.1 : WithTop NNReal) < L) :
    N.restrict {a | (a.1 : WithTop NNReal) < L} = N := by
  classical
  let H : Set (NNReal × E) := {a | (a.1 : WithTop NNReal) < L}
  have hH : MeasurableSet H := measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) measurable_const
  ext B hB
  rw [Measure.restrict_apply hB,h,Measure.sum_apply _ (hB.inter hH),Measure.sum_apply _ hB]
  congr 1
  ext a
  rw [Measure.dirac_apply' _ (hB.inter hH),Measure.dirac_apply' _ hB]
  by_cases ha : a.val ∈ B <;> simp [ha,show a.val ∈ H from hs a.val a.property]
