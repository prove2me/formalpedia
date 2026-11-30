-- Prove2me | solution 1 for FiniteEnergyPlane.setLIntegral_ball_comp_mul_of_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:13:18.546692+00:00
-- url     : https://prove2.me/submissions/e477adbb-ce9a-4251-bf56-8bf4345dccf3

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Isometry



namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- Rotation invariance of the Lebesgue integral over a centred ball in `ℂ`. -/
theorem setLIntegral_ball_comp_mul_of_norm_eq_one_aux (c : ℂ) (hc : ‖c‖ = 1) (r : ℝ)
    (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (0 : ℂ) r, F (c * z) = ∫⁻ z in ball (0 : ℂ) r, F z := by
  set a : Circle := ⟨c, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hc⟩
  set R : ℂ ≃ₗᵢ[ℝ] ℂ := rotation a
  have hR : ∀ z, R z = c * z := fun z => by simp only [R]; rw [rotation_apply]
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hball : ∀ z, (R z ∈ ball (0 : ℂ) r ↔ z ∈ ball (0 : ℂ) r) := fun z => by
    simp [hR, mem_ball_zero_iff, norm_mul, hc]
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  have : (ball (0 : ℂ) r).indicator (fun z => F (c * z)) =
      (fun z => (ball (0 : ℂ) r).indicator F (R z)) := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hball z).2 hz), hR]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz ((hball z).1 h))]
  rw [this]
  exact hmp.lintegral_comp_emb R.toHomeomorph.measurableEmbedding _

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

theorem solution (c : ℂ) (hc : ‖c‖ = 1) (r : ℝ)
    (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (0 : ℂ) r, F (c * z) = ∫⁻ z in ball (0 : ℂ) r, F z :=
  setLIntegral_ball_comp_mul_of_norm_eq_one_aux c hc r F
