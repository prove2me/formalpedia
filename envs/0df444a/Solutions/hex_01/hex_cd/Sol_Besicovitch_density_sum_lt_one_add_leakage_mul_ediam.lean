-- Prove2me | solution 1 for Besicovitch.density_sum_lt_one_add_leakage_mul_ediam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:53:19.883674+00:00
-- url     : https://prove2.me/submissions/5bc0e2af-8b41-4553-bd6f-b0b444cc1b7e

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
public import Theorems.hex_31.hex_5b.Thm_Besicovitch_sum_measure_ball_le_union_add_leakage
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_b2.hex_55.Thm_Besicovitch_measurableSet_finiteBallUnion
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
    (hsupport : support.Nonempty) (center : support → X)
    (radius : support → ℝ) (e : SixPointColor → Set X)
    (μ : Measure X) {β scale : ℝ} {leakage : ℝ≥0∞}
    (hβ : 0 ≤ β) (he : ∀ color, (e color).Nonempty)
    (hcenter : ∀ i, center i ∈ e i.1.1) (hradius_pos : ∀ i, 0 < radius i)
    (hradius_lt : ∀ i, radius i < scale)
    (hradius_le : ∀ i, radius i ≤ (setEDist (e .red) (e .blue)).toReal)
    (hdisjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j)))
    (hdensity : ∀ x ∈ e .red ∪ e .blue, ∀ r : ℝ, 0 < r → r < scale →
      ENNReal.ofReal (2 * β * r) < μ (Metric.ball x r)) (hμ : IsStraightMeasure μ)
    (hleakage : μ (finiteBallUnion support center radius \ (e .red ∪ e .blue)) ≤
      leakage * Metric.ediam (finiteBallUnion support center radius)) :
    ENNReal.ofReal (2 * β * ∑ i : support, radius i) <
      (1 + leakage) * Metric.ediam (finiteBallUnion support center radius) := by
  have hdensity_ball (i : support) : ENNReal.ofReal (2 * β * radius i) <
      μ (Metric.ball (center i) (radius i)) := by
    apply hdensity (center i)
    · cases hcolor : i.1.1
      · exact Or.inl (by simpa [hcolor] using hcenter i)
      · exact Or.inr (by simpa [hcolor] using hcenter i)
    · exact hradius_pos i
    · exact hradius_lt i
  have hdensity_sum : (∑ i : support, ENNReal.ofReal (2 * β * radius i)) <
      ∑ i : support, μ (Metric.ball (center i) (radius i)) := by
    apply ENNReal.sum_lt_sum_of_nonempty
    · obtain ⟨index, hindex⟩ := hsupport
      exact ⟨⟨index, hindex⟩, Finset.mem_univ _⟩
    · exact fun i _ ↦ hdensity_ball i
  have hmass := sum_measure_ball_le_union_add_leakage center radius e μ he hcenter
    hradius_le hdisjoint
  have hupper : (∑ i : support, μ (Metric.ball (center i) (radius i))) ≤
      (1 + leakage) * Metric.ediam (finiteBallUnion support center radius) := by
    calc
      _ ≤ μ (finiteBallUnion support center radius) +
          μ (finiteBallUnion support center radius \ (e .red ∪ e .blue)) := hmass
      _ ≤ Metric.ediam (finiteBallUnion support center radius) +
          leakage * Metric.ediam (finiteBallUnion support center radius) :=
        add_le_add (hμ _ <| measurableSet_finiteBallUnion center radius) hleakage
      _ = _ := by ring
  have hofReal : ENNReal.ofReal (2 * β * ∑ i : support, radius i) =
      ∑ i : support, ENNReal.ofReal (2 * β * radius i) := by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [Finset.mul_sum]
    · exact fun i _ ↦ mul_nonneg (mul_nonneg (by norm_num) hβ) (hradius_pos i).le
  rw [hofReal]
  exact hdensity_sum.trans_le hupper
end Besicovitch
