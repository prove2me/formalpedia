-- Prove2me | solution 1 for MeasureTheory.Measure.volume_setOf_fin_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:09.479674+00:00
-- url     : https://prove2.me/submissions/09a61c07-c460-42bd-b59a-ef4bfb1b7b1d

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Theorems.hex_a5.hex_40.Thm_MeasureTheory_Measure_volume_setOf_fintype_sum_eq

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace MeasureTheory.Measure
theorem _root_.solution {n : ℕ} (hn : 0 < n) (c : ℝ) :
    volume {x : Fin n → ℝ | ∑ i, x i = c} = 0 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact volume_setOf_fintype_sum_eq c
end MeasureTheory.Measure
