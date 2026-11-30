-- Prove2me | solution 1 for Matrix.inversePerspective_jointConvex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:12.761698+00:00
-- url     : https://prove2.me/submissions/b66dcab7-488b-498f-88c1-974c9ac140cf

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
import Theorems.hex_1c.hex_c4.Thm_Matrix_positiveDefiniteSymmetricMatrices_convex
import Theorems.hex_fb.hex_b9.Thm_Matrix_inversePerspectiveBlock_posSemidef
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
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
namespace Matrix
theorem _root_.solution
    {B₁ B₂ : Matrix m k ℝ} {D₁ D₂ : Matrix k k ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let B := a • B₁ + b • B₂
    let D := a • D₁ + b • D₂
    B * D⁻¹ * Bᴴ ≤
      a • (B₁ * D₁⁻¹ * B₁ᴴ) + b • (B₂ * D₂⁻¹ * B₂ᴴ) := by
  intro B D
  let A₁ := B₁ * D₁⁻¹ * B₁ᴴ
  let A₂ := B₂ * D₂⁻¹ * B₂ᴴ
  let A := a • A₁ + b • A₂
  have hD : D.PosDef := by
    exact positiveDefiniteSymmetricMatrices_convex hD₁ hD₂ ha hb hab
  have hblock₁ : (fromBlocks A₁ B₁ B₁ᴴ D₁).PosSemidef :=
    inversePerspectiveBlock_posSemidef B₁ hD₁
  have hblock₂ : (fromBlocks A₂ B₂ B₂ᴴ D₂).PosSemidef :=
    inversePerspectiveBlock_posSemidef B₂ hD₂
  have hblock_combo :
      (a • fromBlocks A₁ B₁ B₁ᴴ D₁ +
        b • fromBlocks A₂ B₂ B₂ᴴ D₂).PosSemidef :=
    (hblock₁.smul ha).add (hblock₂.smul hb)
  have hblock : (fromBlocks A B Bᴴ D).PosSemidef := by
    convert hblock_combo using 1
    simp [A, B, D, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  cases hD.isUnit.nonempty_invertible
  have hschur : (A - B * D⁻¹ * Bᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ (A := A) B hD).mp hblock
  rw [Matrix.le_iff]
  simpa [A, A₁, A₂] using hschur
end Matrix
