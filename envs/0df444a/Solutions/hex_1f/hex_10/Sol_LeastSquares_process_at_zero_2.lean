-- Prove2me | solution 2 for LeastSquares.process_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:40:34.01395+00:00
-- url     : https://prove2.me/submissions/50360f52-ec0a-4894-81e4-4b96324a2e03

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
theorem solution {w : Fin n → ℝ} {x : Fin n → X} :
    (n : ℝ)⁻¹ * ∑ i, w i * (0 : X → ℝ) (x i) = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
