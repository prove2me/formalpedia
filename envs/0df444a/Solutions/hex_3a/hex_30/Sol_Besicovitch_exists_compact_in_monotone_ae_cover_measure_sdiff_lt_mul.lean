-- Prove2me | solution 1 for Besicovitch.exists_compact_in_monotone_ae_cover_measure_sdiff_lt_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:37.059787+00:00
-- url     : https://prove2.me/submissions/2b1217fc-462e-4a90-b7aa-55c4c19e4d55

module
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Theorems.hex_80.hex_e7.Thm_Besicovitch_exists_compact_in_monotone_ae_cover_measure_sdiff_lt

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open Besicovitch
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [T2Space X]
namespace Besicovitch
theorem _root_.solution {mu : Measure X}
    [Measure.InnerRegularCompactLTTop mu] {A : Set X} (hA : MeasurableSet A)
    (hA_pos : 0 < mu A) (hA_finite : mu A ≠ ∞) {G : ℕ → Set X}
    (hG_measurable : ∀ n, MeasurableSet (G n)) (hG_subset : ∀ n, G n ⊆ A)
    (hG_mono : Monotone G) (hcovered : ∀ᵐ x ∂mu.restrict A, x ∈ ⋃ n, G n)
    {coefficient : ℝ≥0∞} (hcoefficient_pos : 0 < coefficient)
    (hcoefficient_finite : coefficient ≠ ∞) :
    ∃ (n : ℕ) (F : Set X), IsCompact F ∧ F ⊆ G n ∧
      mu (A \ F) < coefficient * mu F := by
  let halfMass := mu A / 2
  let tolerance := min halfMass (coefficient * halfMass)
  have hhalf_pos : 0 < halfMass := ENNReal.div_pos hA_pos.ne' (by norm_num)
  have htolerance_pos : 0 < tolerance := by
    rw [lt_min_iff]
    exact ⟨hhalf_pos, ENNReal.mul_pos hcoefficient_pos.ne' hhalf_pos.ne'⟩
  obtain ⟨n, F, hF_compact, hFG, herror⟩ :=
    exists_compact_in_monotone_ae_cover_measure_sdiff_lt hA hA_finite hG_measurable
      hG_subset hG_mono hcovered htolerance_pos
  refine ⟨n, F, hF_compact, hFG, ?_⟩
  have hFA : F ⊆ A := hFG.trans (hG_subset n)
  have hF_measurable : MeasurableSet F := hF_compact.isClosed.measurableSet
  have herror_half : mu (A \ F) < halfMass := herror.trans_le (min_le_left _ _)
  have herror_scaled : mu (A \ F) < coefficient * halfMass :=
    herror.trans_le (min_le_right _ _)
  have hdecomposition : mu (A \ F) + mu F = mu A := by
    simpa only [inter_eq_right.mpr hFA] using
      measure_sdiff_add_inter (μ := mu) A hF_measurable
  have hhalf_lt : halfMass < mu F := by
    by_contra h
    have hF_le : mu F ≤ halfMass := le_of_not_gt h
    have hF_finite : mu F ≠ ∞ :=
      ne_top_of_le_ne_top hA_finite (measure_mono hFA)
    have hsum_lt : mu (A \ F) + mu F < halfMass + halfMass :=
      ENNReal.add_lt_add_of_lt_of_le hF_finite herror_half hF_le
    have : mu A < mu A := by
      calc
        mu A = mu (A \ F) + mu F := hdecomposition.symm
        _ < halfMass + halfMass := hsum_lt
        _ = mu A := ENNReal.add_halves (mu A)
    exact this.false
  exact herror_scaled.trans <|
    ENNReal.mul_lt_mul_right hcoefficient_pos.ne' hcoefficient_finite hhalf_lt
end Besicovitch
