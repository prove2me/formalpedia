-- Prove2me | solution 1 for Besicovitch.inter_colorBallUnion_subset_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:06.369775+00:00
-- url     : https://prove2.me/submissions/fbd4f6ff-5566-4c5f-873b-f4defcd06d45

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
public import Theorems.hex_36.hex_ad.Thm_Besicovitch_ball_disjoint_of_le_setEDist_toReal
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
public import Theorems.hex_0b.hex_63.Thm_Besicovitch_setEDist_comm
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
omit [MeasurableSpace X] [OpensMeasurableSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset SixPointIndex}
    (center : support → X) (radius : support → ℝ)
    (e : SixPointColor → Set X)
    (he : ∀ color, (e color).Nonempty) (hcenter : ∀ i, center i ∈ e i.1.1)
    (hradius : ∀ i, radius i ≤ (setEDist (e .red) (e .blue)).toReal) :
    colorBallUnion support center radius .red ∩ colorBallUnion support center radius .blue ⊆
      finiteBallUnion support center radius \ (e .red ∪ e .blue) := by
  rintro x ⟨hxred, hxblue⟩
  obtain ⟨i, hired, hxi⟩ := mem_colorBallUnion.mp hxred
  obtain ⟨j, hjblue, hxj⟩ := mem_colorBallUnion.mp hxblue
  have hred : Disjoint (Metric.ball (center i) (radius i)) (e .blue) := by
    apply ball_disjoint_of_le_setEDist_toReal (he .red) (he .blue)
    · simpa [hired] using hcenter i
    · exact hradius i
  have hblue : Disjoint (Metric.ball (center j) (radius j)) (e .red) := by
    apply ball_disjoint_of_le_setEDist_toReal (he .blue) (he .red)
    · simpa [hjblue] using hcenter j
    · rw [setEDist_comm]
      exact hradius j
  refine ⟨mem_finiteBallUnion.mpr ⟨i, hxi⟩, ?_⟩
  rw [mem_union, not_or]
  exact ⟨hblue.notMem_of_mem_left hxj, hred.notMem_of_mem_left hxi⟩
end Besicovitch
