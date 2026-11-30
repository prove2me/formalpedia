-- Prove2me | solution 1 for Matrix.traceRightMulLinearMap_mono_of_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:10.33091+00:00
-- url     : https://prove2.me/submissions/aba84b20-e356-4b6e-ba7b-13b1f91e943d

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_b1.hex_7e.Thm_Matrix_trace_mul_nonneg_of_posSemidef
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution {X Y Z : Matrix n n ℝ}
    (hX : X.PosSemidef) (hYZ : Y ≤ Z) :
    traceRightMulLinearMap Y X ≤ traceRightMulLinearMap Z X := by
  rw [traceRightMulLinearMap_apply, traceRightMulLinearMap_apply]
  have hdiff : (Z - Y).PosSemidef := Matrix.le_iff.mp hYZ
  have hnonneg : 0 ≤ trace (X * (Z - Y)) :=
    trace_mul_nonneg_of_posSemidef hX hdiff
  have htrace_sub : trace (X * (Z - Y)) = trace (X * Z) - trace (X * Y) := by
    simp [mul_sub, trace_sub]
  linarith
end Matrix
