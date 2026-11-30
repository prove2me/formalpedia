-- Prove2me | solution 1 for Matrix.continuousOn_cfc_log_positiveDefiniteSymmetricMatrices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:17.177559+00:00
-- url     : https://prove2.me/submissions/f802890e-b9c0-40c6-9737-91b233d58a77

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
import Theorems.hex_99.hex_2f.Thm_Matrix_realToCStarMatrixStarAlgHom_map_log_of_posDef
import Theorems.hex_97.hex_17.Thm_Matrix_realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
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
theorem _root_.solution :
    ContinuousOn (fun X : Matrix n n ℝ => CFC.log X)
      (positiveDefiniteSymmetricMatrices n) := by
  letI : IsometricContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := CStarMatrix n n ℂ)
  let φ := realMatrixToCStarMatrixStarAlgHom (n := n)
  have hφ_cont : ContinuousOn (fun X : Matrix n n ℝ => φ X)
      (positiveDefiniteSymmetricMatrices n) :=
    (φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional).continuousOn
  have hlog_cstar : ContinuousOn (fun X : Matrix n n ℝ => CFC.log (φ X))
      (positiveDefiniteSymmetricMatrices n) := by
    exact (CFC.continuousOn_log (A := CStarMatrix n n ℂ)).comp hφ_cont (by
      intro X hX
      exact ⟨(show IsSelfAdjoint X from hX.isHermitian).map φ,
        (realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef (n := n) hX).isUnit⟩)
  change ContinuousOn (fun X : Matrix n n ℝ => fun i j => (CFC.log X) i j)
    (positiveDefiniteSymmetricMatrices n)
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  have hentry : ContinuousOn
      (fun X : Matrix n n ℝ => ((CFC.log (φ X) : CStarMatrix n n ℂ) i j).re)
      (positiveDefiniteSymmetricMatrices n) := by
    have hev : Continuous (fun M : CStarMatrix n n ℂ => (M i j).re) := by fun_prop
    exact hev.comp_continuousOn hlog_cstar
  refine hentry.congr ?_
  intro X hX
  have hmap := realToCStarMatrixStarAlgHom_map_log_of_posDef (n := n) hX
  have hentry_complex : ((CFC.log X i j : ℝ) : ℂ) =
      (CFC.log (φ X) : CStarMatrix n n ℂ) i j := by
    have h := congr_fun (congr_fun hmap i) j
    dsimp [φ, realMatrixToCStarMatrixStarAlgHom, realMatrixToComplexMatrixStarAlgHom,
      CStarMatrix.ofMatrixStarAlgEquiv, CStarMatrix.ofMatrixRingEquiv, CStarMatrix.ofMatrix]
      at h ⊢
    change (((CFC.log X).map Complex.ofReal) i j) =
      (CFC.log ((X.map Complex.ofReal : Matrix n n ℂ)) : Matrix n n ℂ) i j at h
    change ((CFC.log X i j : ℝ) : ℂ) =
      (CFC.log ((X.map Complex.ofReal : Matrix n n ℂ)) : Matrix n n ℂ) i j
    simpa [Matrix.map_apply] using h
  have hreal := congrArg Complex.re hentry_complex
  simpa using hreal
end Matrix
