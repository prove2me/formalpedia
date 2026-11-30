-- Prove2me | solution 1 for SYK.MatrixAnalysis.trace_exp_smul_of_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:46.109127+00:00
-- url     : https://prove2.me/submissions/4a02ca6b-47be-458c-8ada-cb33152cfb2c

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
namespace SYK.MatrixAnalysis
theorem _root_.solution (H : Matrix n n 𝕜)
    (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (β • H)).trace =
      ∑ j, (Real.exp (β * hH.eigenvalues j) : 𝕜) := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hstar : star (↑hH.eigenvectorUnitary : Matrix n n 𝕜) =
      (↑hH.eigenvectorUnitary : Matrix n n 𝕜)⁻¹ :=
    (Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hH.eigenvectorUnitary)).symm
  rw [hstar]
  rw [Matrix.exp_conj _ _ Unitary.isUnit_coe, Matrix.trace_mul_comm]
  rw [← mul_assoc, ← hstar, Unitary.coe_star_mul_self, one_mul]
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.coe_exp]
  simp only [Pi.smul_apply, Function.comp_apply]
  rw [RCLike.real_smul_ofReal, ← RCLike.ofReal_mul]
  change NormedSpace.exp ((β * hH.eigenvalues i : ℝ) : 𝕜) =
    (Real.exp (β * hH.eigenvalues i) : 𝕜)
  simpa only [RCLike.ofReal_alg, ← Real.exp_eq_exp_ℝ] using
    (NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜)
      (β * hH.eigenvalues i)).symm
end SYK.MatrixAnalysis
