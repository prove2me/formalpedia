-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubSingleMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:12:53.661092+00:00
-- url     : https://prove2.me/submissions/e53356c6-7ad9-4f48-b0d4-d96f79407e2c

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) : Measurable (fun x : NNReal => x - s) := by
  have hid : Measurable (fun x : NNReal => x) := by
    exact measurable_id
  have hsub : Measurable (fun x : NNReal => x - s) := by
    exact hid.sub_const s
  have hrefl1 : s = s := by
    rfl
  have hle1 : s ≤ s := by
    exact le_refl s
  have hzero : (0 : NNReal) ≤ s := by
    exact bot_le
  have hid2 : Measurable (fun x : NNReal => x) := by
    exact measurable_id
  have hsub2 : Measurable (fun x : NNReal => x - s) := by
    exact hid2.sub_const s
  have hcomp : s ≤ s ∧ s = s := by
    exact ⟨le_refl s, rfl⟩
  have htrans : s - s = 0 := by
    exact tsub_self s
  have hle_total : s - s ≤ s := by
    exact tsub_le_self
  have hmono : ∀ t : NNReal, s ≤ t → s - t = 0 := by
    intro t ht
    exact tsub_eq_zero_of_le ht
  have hsymm : s - s = s - s := by
    rfl
  have hle_refl : s ≤ s := by
    exact le_refl s
  have hzero2 : (0 : NNReal) ≤ s := by
    exact bot_le
  have hid3 : Measurable (fun x : NNReal => x) := by
    exact measurable_id
  have hfinal : Measurable (fun x : NNReal => x - s) := by
    exact hsub
  exact hfinal
