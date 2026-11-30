-- Prove2me | solution 1 for Auto.aux_sqrtGaussianDecayKernel_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:26.540886+00:00
-- url     : https://prove2.me/submissions/e5077d1d-08de-40da-9d70-a3951b5cf59c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_0a.hex_44.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_summable
public import Theorems.hex_99.hex_26.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
public import Theorems.hex_e7.hex_fe.Thm_Auto_aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
public import Theorems.hex_4d.hex_36.Thm_Auto_aux_sqrtGaussianCoefficient_nonneg
public import Theorems.hex_9d.hex_9e.Thm_Auto_aux_sqrtGaussianDecayKernel_hasSum
public import Theorems.hex_d7.hex_39.Thm_Auto_gaussianRescale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    HasDerivAt aux_sqrtGaussianDecayKernel
      (∑' n : ℕ, aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x) x := by
  let g : ℕ → ℝ → ℝ := fun n z => aux_sqrtGaussianCoefficient n *
    gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ)) z
  let g' : ℕ → ℝ → ℝ := fun n z => aux_sqrtGaussianCoefficient n *
    deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) z
  let c : ℝ := C_gaussianBumpDecay 1 2
  have hsum : Summable (fun n : ℕ => c * aux_sqrtGaussianCoefficient n) :=
    aux_derivativeDiagonalSquareRoot_coefficient_summable.mul_left c
  have htsum : HasDerivAt (fun z : ℝ => ∑' n : ℕ, g n z) (∑' n : ℕ, g' n x) x := by
    refine hasDerivAt_tsum (g := g) (g' := g') (y₀ := 0) hsum ?_ ?_ ?_ x
    · intro n y
      dsimp [g, g']
      rw [(gaussianRescale_hasDerivAt (Real.sqrt ((n + 1 : ℕ) : ℝ)) y).deriv]
      exact (gaussianRescale_hasDerivAt (Real.sqrt ((n + 1 : ℕ) : ℝ)) y).const_mul
        (aux_sqrtGaussianCoefficient n)
    · intro n y
      simp only [g', Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (aux_sqrtGaussianCoefficient_nonneg n)]
      have h := aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
        (x := y) (aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le n)
      calc
        aux_sqrtGaussianCoefficient n *
            |deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) y| ≤
            aux_sqrtGaussianCoefficient n * c :=
          mul_le_mul_of_nonneg_left (by simpa only [c] using h)
            (aux_sqrtGaussianCoefficient_nonneg n)
        _ = c * aux_sqrtGaussianCoefficient n := by ring
    · simpa only [g, Nat.cast_add, Nat.cast_one] using
        (aux_sqrtGaussianDecayKernel_hasSum 0).summable
  have hfun : (fun z : ℝ => ∑' n : ℕ, g n z) = aux_sqrtGaussianDecayKernel := by
    funext z
    simpa only [g, Nat.cast_add, Nat.cast_one] using
      (aux_sqrtGaussianDecayKernel_hasSum z).tsum_eq
  rw [hfun] at htsum
  simpa only [g'] using htsum
end Auto
