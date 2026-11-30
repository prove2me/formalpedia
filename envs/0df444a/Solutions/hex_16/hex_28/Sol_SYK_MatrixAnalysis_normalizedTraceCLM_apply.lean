-- Prove2me | solution 1 for SYK.MatrixAnalysis.normalizedTraceCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:05.183035+00:00
-- url     : https://prove2.me/submissions/bc623c3a-6a02-4411-b30d-5381ed157744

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
namespace SYK.MatrixAnalysis
theorem _root_.solution (A : Matrix n n 𝕜) :
    normalizedTraceCLM A = normalizedTrace A := by
  simp [normalizedTraceCLM, normalizedTrace]
end SYK.MatrixAnalysis
