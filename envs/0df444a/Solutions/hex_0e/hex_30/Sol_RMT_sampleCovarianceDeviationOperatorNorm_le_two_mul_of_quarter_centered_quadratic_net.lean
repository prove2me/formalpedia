-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:59.381199+00:00
-- url     : https://prove2.me/submissions/2ed66553-8840-4a99-bda3-7f20fcf45b08

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_d2.hex_93.Thm_RMT_inner_sampleCovarianceDeviation_toEuclideanLin
import Theorems.hex_fb.hex_c2.Thm_RMT_sampleCovarianceDeviation_isSymm
import Theorems.hex_fd.hex_e4.Thm_RMT_matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n : ℕ} {u : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet,
      |(m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ u) :
    sampleCovarianceDeviationOperatorNorm A ≤ 2 * u := by
  unfold sampleCovarianceDeviationOperatorNorm
  refine matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
    (sampleCovarianceDeviation A) (sampleCovarianceDeviation_isSymm A) N hu ?_
  intro x hx
  rw [inner_sampleCovarianceDeviation_toEuclideanLin]
  exact hnet x hx
end RMT
