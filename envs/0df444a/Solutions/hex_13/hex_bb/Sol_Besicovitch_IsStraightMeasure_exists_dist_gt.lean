-- Prove2me | solution 1 for Besicovitch.IsStraightMeasure.exists_dist_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:34.122481+00:00
-- url     : https://prove2.me/submissions/40154402-4a53-4418-bd96-2dafbbbd49b8

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
namespace IsStraightMeasure
theorem _root_.solution {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} (hμ : IsStraightMeasure μ) {s : Set Y}
    (hs : MeasurableSet s) {a : ℝ} (ha : ENNReal.ofReal a < μ s) :
    ∃ x ∈ s, ∃ y ∈ s, a < dist x y := by
  by_contra h
  have hall : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ a := by
    intro x hx y hy
    by_contra hxy
    exact h ⟨x, hx, y, hy, lt_of_not_ge hxy⟩
  have hed : Metric.ediam s ≤ ENNReal.ofReal a :=
    Metric.ediam_le_of_forall_dist_le hall
  exact (not_lt_of_ge hed) (ha.trans_le (hμ s hs))
end IsStraightMeasure
end Besicovitch
