-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_kernel_deriv_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:42.358551+00:00
-- url     : https://prove2.me/submissions/d7e5f394-7643-43ff-b111-b7258c022405

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_12.hex_0c.Thm_Auto_aux_sqrtGaussianDecayKernel_hasDerivAt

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
    deriv aux_sqrtGaussianDecayKernel x =
      ∑' n : ℕ, aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x :=
  (aux_sqrtGaussianDecayKernel_hasDerivAt x).deriv
end Auto
