-- Prove2me | solution 1 for ALCS.eLpNorm_zeroExt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:45.213576+00:00
-- url     : https://prove2.me/submissions/d01f38a1-c07b-4324-b2e5-cec9f7001fcb

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}
namespace ALCS
theorem _root_.solution (u : Lp U p muPlus) :
    eLpNorm (zeroExt ⇑u) p volume = eLpNorm (⇑u) p muPlus :=
  eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici
end ALCS
