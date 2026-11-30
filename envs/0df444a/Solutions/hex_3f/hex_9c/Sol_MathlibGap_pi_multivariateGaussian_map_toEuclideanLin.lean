-- Prove2me | solution 1 for MathlibGap.pi_multivariateGaussian_map_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T16:52:39.333094+00:00
-- url     : https://prove2.me/submissions/98c3b206-eaca-4407-b24a-dd36d13b5235

import Mathlib
import Theorems.hex_d6.hex_8a.Thm_MathlibGap_multivariateGaussian_map_toEuclideanLin

open MeasureTheory ProbabilityTheory
open scoped Matrix

theorem solution {m n k : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosSemidef) (C : Matrix (Fin k) (Fin m) ℝ) :
    Measure.pi (fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (C * S * Cᵀ)) =
      (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) S).map
        (fun Z i => Matrix.toEuclideanLin C (Z i)) := by
  have h := MathlibGap.multivariateGaussian_map_toEuclideanLin S hS C
  have hL : Measurable fun x : EuclideanSpace ℝ (Fin m) => Matrix.toEuclideanLin C x := by fun_prop
  rw [← h, Measure.pi_map_pi (f := fun _ x => Matrix.toEuclideanLin C x) (fun _ => hL.aemeasurable)]
  rfl
