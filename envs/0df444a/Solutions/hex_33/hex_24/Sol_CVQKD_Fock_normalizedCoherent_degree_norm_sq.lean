-- Prove2me | solution 1 for CVQKD.Fock.normalizedCoherent_degree_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:41.365872+00:00
-- url     : https://prove2.me/submissions/f4543a59-4a9a-4d84-87b8-039499ce218e

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Theorems.hex_e8.hex_54.Thm_CVQKD_Fock_unnormalizedCoherent_degree

noncomputable section

section
/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/

open scoped BigOperators ComplexOrder Topology
open Matrix Filter
namespace CVQKD.Fock
open FockKernelSeries

private theorem kernelCoeff_self_re (n k : ℕ) (hn : 0 < n) (A : ParameterMatrix) :
    (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det k).re =
      ∑ j ∈ Finset.range (k + 1), Gaussian.degreeCoefficient n j *
        Gaussian.degreeCoefficient n (k-j) * singularSquareX A ^ j * singularSquareY A ^ (k-j) := by
  rw [trace_conjTranspose_mul_self_singularSquares, det_conjTranspose_mul_self_singularSquares]
  cases n with
  | zero => omega
  | succ d =>
    rw [Complex.ofReal_add, Complex.ofReal_mul, kernelCoeff_eq_binomial_convolution]
    simp only [Complex.re_sum, Gaussian.degreeCoefficient]
    have hj : ∀ j : ℕ, d + 1 + j - 1 = d + j := by omega
    simp only [hj]
    apply Finset.sum_congr rfl
    intro j hj
    norm_cast

/-- The scalar radial probability uses the actual squared singular values. -/
private theorem kernelCoeff_self_degreeProbability (n k : ℕ) (hn : 0 < n) (A : ParameterMatrix) :
    normalizingDeterminant A ^ n *
      (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det k).re =
        Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [kernelCoeff_self_re n k hn]
  simp only [normalizingDeterminant, mul_pow, Gaussian.degreeProbability]
end CVQKD.Fock
end

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem solution (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (k : ℕ) :
    ‖occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (normalizedCoherent n A)‖ ^ 2 =
        Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by
  rw [normalizedCoherent, LinearMapClass.map_smul_of_tower,
    unnormalizedCoherent_degree n hn A hA k, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, coherentPrefactor_sq n A hA,
    norm_sq_eq_re_inner (𝕜 := ℂ), coherentSector_inner_kernelCoeff]
  exact kernelCoeff_self_degreeProbability n k hn A
