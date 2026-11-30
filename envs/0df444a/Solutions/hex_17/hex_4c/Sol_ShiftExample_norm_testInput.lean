-- Prove2me | solution 1 for ShiftExample.norm_testInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:29.432183+00:00
-- url     : https://prove2.me/submissions/1b5aeef1-23b4-4d64-8c2f-ffe44c7228df

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_ff.hex_f8.Thm_ShiftExample_p_ne_zero

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}
namespace ShiftExample
theorem _root_.solution (hp : p ≠ ∞) {t : ℝ} (ht : 0 ≤ t) :
    ‖testInput p t‖ = t ^ (1 / p.toReal) := by
  rw [testInput, norm_indicatorConstLp p_ne_zero hp, norm_one, one_mul, measureReal_def,
    muPlus_Ico, ENNReal.toReal_ofReal ht]
end ShiftExample
