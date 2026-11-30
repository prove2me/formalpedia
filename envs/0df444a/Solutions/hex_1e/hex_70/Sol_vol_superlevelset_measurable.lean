-- Prove2me | solution 1 for vol_superlevelset_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:10.743659+00:00
-- url     : https://prove2.me/submissions/58809427-96f1-4347-ae44-f36fe97c2a63

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution (f : ℝ → ENNReal)
    : Measurable (fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}) := by
  apply Antitone.measurable
  intro a b hab
  apply measure_mono
  simp only [setOf_subset_setOf]
  intro z hz
  calc
    ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hab
    _ ≤ f z := hz
