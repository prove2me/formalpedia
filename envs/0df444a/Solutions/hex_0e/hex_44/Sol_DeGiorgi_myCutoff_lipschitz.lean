-- Prove2me | solution 1 for DeGiorgi.myCutoff_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:48:30.023291+00:00
-- url     : https://prove2.me/submissions/22228da2-d172-4c61-9c52-093769f76e2d

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Theorems.hex_4b.hex_48.Thm_DeGiorgi_smoothTransition_lipschitz
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma radial_lipschitz (x₀ : E) {r R : ℝ} (hrR : r < R) :
    LipschitzWith ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.2 hrR).le⟩
      (fun x : E => (R - ‖x - x₀‖) / (R - r)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [dist_eq_norm, Real.norm_eq_abs]
    change |(R - ‖x - x₀‖) / (R - r) - (R - ‖y - x₀‖) / (R - r)| ≤ (R - r)⁻¹ * ‖x - y‖
    have hpos : (0 : ℝ) < R - r := sub_pos.2 hrR
    have key : abs (‖y - x₀‖ - ‖x - x₀‖) ≤ ‖x - y‖ := calc
      abs (‖y - x₀‖ - ‖x - x₀‖) ≤ ‖(y - x₀) - (x - x₀)‖ := by
        exact abs_norm_sub_norm_le (y - x₀) (x - x₀)
      _ = ‖y - x‖ := by congr 1; abel
      _ = ‖x - y‖ := by exact norm_sub_rev y x
    have hsub : (R - ‖x - x₀‖) / (R - r) - (R - ‖y - x₀‖) / (R - r) =
        (‖y - x₀‖ - ‖x - x₀‖) / (R - r) := by ring
    rw [hsub, abs_div, abs_of_pos hpos, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right key hpos.le
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution (x₀ : E) {r R : ℝ} (hrR : r < R) :
    LipschitzWith (Mst * ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.2 hrR).le⟩)
      (myCutoff x₀ r R) :=
  smoothTransition_lipschitz.comp (radial_lipschitz x₀ hrR)
end DeGiorgi
