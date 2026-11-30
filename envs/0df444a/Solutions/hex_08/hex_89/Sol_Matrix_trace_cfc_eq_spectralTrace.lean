-- Prove2me | solution 1 for Matrix.trace_cfc_eq_spectralTrace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:36:26.808816+00:00
-- url     : https://prove2.me/submissions/6e1c566c-b989-4427-a35f-8d424cad22b6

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
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
theorem _root_.solution {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (f : ℝ → ℝ) :
    trace (cfc f X) = spectralTrace hX f := by
  rw [hX.cfc_eq f, Matrix.IsHermitian.cfc]
  simp [spectralTrace, trace_mul_cycle]
  unfold Matrix.IsHermitian.eigenvalues Matrix.IsHermitian.eigenvalues₀
    Matrix.IsHermitian.eigenvaluesToEuclideanLin
  rw [Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm]
  intro x
  rfl
end Matrix
