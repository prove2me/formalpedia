-- Prove2me | solution 1 for Besicovitch.sum_measure_ball_le_union_add_leakage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:43.15717+00:00
-- url     : https://prove2.me/submissions/c4ff45ee-8bee-412c-b0ba-00d1c2cce724

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
public import Theorems.hex_cc.hex_09.Thm_Besicovitch_finiteBallUnion_eq_union_colorBallUnion
public import Theorems.hex_70.hex_dc.Thm_Besicovitch_measurableSet_colorBallUnion
public import Theorems.hex_5c.hex_5f.Thm_Besicovitch_measure_colorBallUnion
public import Theorems.hex_23.hex_c8.Thm_Besicovitch_inter_colorBallUnion_subset_sdiff
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
public import Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
attribute [local simp] Besicovitch.finiteBallUnion_nonempty
attribute [local simp] Besicovitch.mem_finiteBallUnion
attribute [local simp] Besicovitch.setEDist_empty_left


attribute [local simp] Besicovitch.mem_colorBallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset SixPointIndex}
    (center : support → X) (radius : support → ℝ)
    (e : SixPointColor → Set X)
    (μ : Measure X) (he : ∀ color, (e color).Nonempty)
    (hcenter : ∀ i, center i ∈ e i.1.1)
    (hradius : ∀ i, radius i ≤ (setEDist (e .red) (e .blue)).toReal)
    (hdisjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j))) :
    (∑ i : support, μ (Metric.ball (center i) (radius i))) ≤
      μ (finiteBallUnion support center radius) +
        μ (finiteBallUnion support center radius \ (e .red ∪ e .blue)) := by
  have hmeasure (color : SixPointColor) :=
    measure_colorBallUnion center radius color μ hdisjoint
  have hsum : (∑ i : support, μ (Metric.ball (center i) (radius i))) =
      μ (colorBallUnion support center radius .red) +
        μ (colorBallUnion support center radius .blue) := by
    calc
      _ = ∑ color : SixPointColor, ∑ i : {i : support // i.1.1 = color},
          μ (Metric.ball (center i.1) (radius i.1)) :=
        (Fintype.sum_fiberwise (fun i : support ↦ i.1.1)
          (fun i ↦ μ (Metric.ball (center i) (radius i)))).symm
      _ = ∑ color : SixPointColor, μ (colorBallUnion support center radius color) := by
        apply Finset.sum_congr rfl
        intro color _
        exact (hmeasure color).symm
      _ = _ := by
        rw [show (Finset.univ : Finset SixPointColor) = {.red, .blue} by
          ext color
          cases color <;> simp]
        simp
  rw [hsum, ← measure_union_add_inter _
    (measurableSet_colorBallUnion support center radius .blue)]
  rw [← finiteBallUnion_eq_union_colorBallUnion]
  exact add_le_add le_rfl (measure_mono <|
    inter_colorBallUnion_subset_sdiff center radius e he hcenter hradius)
end Besicovitch
