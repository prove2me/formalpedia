-- Prove2me | solution 1 for ALCS.concat_truncate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:56.466653+00:00
-- url     : https://prove2.me/submissions/af6b4b81-5775-4024-a310-cb3ea4fd9101

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_f9.hex_b6.Thm_ALCS_concat_congr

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
theorem _root_.solution (τ : ℝ) (u : Lp U p muPlus) :
    ⇑(truncate τ u) =ᵐ[muPlus] concat τ ⇑u ⇑(0 : Lp U p muPlus) := by
  have hraw : (Set.Iio τ).indicator ⇑u = concat τ ⇑u (fun _ => (0 : U)) := by
    funext s
    by_cases hs : s < τ
    · simp only [Set.indicator_of_mem (Set.mem_Iio.2 hs), concat, if_pos hs]
    · simp only [Set.indicator_of_notMem (fun h => hs (Set.mem_Iio.1 h)), concat, if_neg hs]
  exact ((Lp.memLp u).indicator measurableSet_Iio).coeFn_toLp.trans
    ((Filter.EventuallyEq.of_eq hraw).trans
      (concat_congr τ (Filter.EventuallyEq.refl _ _) (Lp.coeFn_zero U p muPlus).symm))
end ALCS
