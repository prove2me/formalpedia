-- Prove2me | solution 1 for SYK.MatrixAnalysis.exp_add_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:18.981456+00:00
-- url     : https://prove2.me/submissions/0d74e32b-d1c5-41f1-aa55-2871ecdfbd25

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one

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
open scoped Nat
namespace SYK.MatrixAnalysis
theorem _root_.solution (X : Matrix n n 𝕜) (c : ℝ) :
    NormedSpace.exp (X + ((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) =
      ((Real.exp c : ℝ) : 𝕜) • NormedSpace.exp X := by
  have hcomm : Commute X (((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) :=
    (Commute.one_right X).smul_right _
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have h1 : ((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) = Matrix.diagonal (fun _ => ((c : ℝ) : 𝕜)) :=
    Matrix.smul_one_eq_diagonal _
  have hexp : NormedSpace.exp (fun _ : n => ((c : ℝ) : 𝕜)) = fun _ => ((Real.exp c : ℝ) : 𝕜) := by
    funext i
    rw [Pi.coe_exp]
    simpa only [RCLike.ofReal_alg, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜) c).symm
  have h2 : Matrix.diagonal (fun _ : n => ((Real.exp c : ℝ) : 𝕜)) =
      ((Real.exp c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) :=
    (Matrix.smul_one_eq_diagonal _).symm
  rw [h1, Matrix.exp_diagonal, hexp, h2, Matrix.mul_smul, Matrix.mul_one]
end SYK.MatrixAnalysis
