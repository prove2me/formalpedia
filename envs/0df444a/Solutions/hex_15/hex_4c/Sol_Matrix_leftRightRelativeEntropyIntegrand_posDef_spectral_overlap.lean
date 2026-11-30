-- Prove2me | solution 1 for Matrix.leftRightRelativeEntropyIntegrand_posDef_spectral_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:55.327155+00:00
-- url     : https://prove2.me/submissions/a9fa07e8-0180-41e0-8c66-a9421a2b0cd1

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
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_fb.hex_4e.Thm_Matrix_leftRightRelativeEntropyIntegrand_posDef_spectral
import Theorems.hex_9a.hex_8f.Thm_Matrix_posDef_spectral_difference_twoSided_entries
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j)) := by
  intro U V d e C
  rw [leftRightRelativeEntropyIntegrand_posDef_spectral hA hB ht]
  change
    ∑ i, ∑ j,
        ((star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j) ^ 2 /
            (d i + t * e j) =
      ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j))
  have hentry :
      ∀ i j,
        (star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j =
          (d i - e j) * C i j := by
    simpa [U, V, d, e, C] using posDef_spectral_difference_twoSided_entries hA hB
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [hentry i j]
  ring
end Matrix
