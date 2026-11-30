-- Prove2me | solution 1 for Matrix.realToCStarMatrixStarAlgHom_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:22.983307+00:00
-- url     : https://prove2.me/submissions/aa3350a8-c9c0-4c80-80e2-d001f97a0e4e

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
import Theorems.hex_8c.hex_fd.Thm_Matrix_realToCStarMatrixStarAlgHom_nonneg_iff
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
theorem _root_.solution {A B : Matrix n n ℝ} :
    realMatrixToCStarMatrixStarAlgHom (n := n) A ≤
      realMatrixToCStarMatrixStarAlgHom (n := n) B ↔ A ≤ B := by
  constructor
  · intro hAB
    have hsub :
        0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) (B - A) := by
      simpa [map_sub] using sub_nonneg.mpr hAB
    exact sub_nonneg.mp ((realToCStarMatrixStarAlgHom_nonneg_iff (n := n)).mp hsub)
  · intro hAB
    have hsub : 0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) (B - A) :=
      (realToCStarMatrixStarAlgHom_nonneg_iff (n := n)).mpr (sub_nonneg.mpr hAB)
    exact sub_nonneg.mp (by simpa [map_sub] using hsub)
end Matrix
