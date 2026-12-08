-- Prove2me | solution 2 for SYK.MatrixAnalysis.normalizedTraceCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:34:31.553113+00:00
-- url     : https://prove2.me/submissions/b8ec1aa4-bf85-405c-a3d6-4c28d34df924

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
omit [DecidableEq n]
theorem solution (A : Matrix n n 𝕜) :
    normalizedTraceCLM A = normalizedTrace A := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold normalizedTraceCLM; try unfold normalizedTrace; first | rfl | simp_all | ring | omega | grind | aesop)
