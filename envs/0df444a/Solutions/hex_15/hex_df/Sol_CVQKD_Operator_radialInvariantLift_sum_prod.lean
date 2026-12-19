-- Prove2me | solution 1 for CVQKD.Operator.radialInvariantLift_sum_prod
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:08.626509+00:00
-- url     : https://prove2.me/submissions/bdd7beb8-1da9-4842-9003-0b8de8f7ead7

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum

noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution {E : Type*} (F : ℝ → ℝ → E)
    (hF : ∀ x y, F x y = F y x) (x y : ℝ) :
    radialInvariantLift F (x+y) (x*y) = F x y := by
  unfold radialInvariantLift
  rw [show (x+y)^2-4*(x*y)=(x-y)^2 by ring, Real.sqrt_sq_eq_abs]
  by_cases hxy : y ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    congr 1 <;> ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hxy))]
    convert! hF y x using 1
    congr 1 <;> ring
