-- Prove2me | solution 1 for SYK.gibbsOperator_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:26.380131+00:00
-- url     : https://prove2.me/submissions/2c9f18ba-0bc6-4c7b-bdfb-5de198ea4dc0

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution (β : NNReal) {H : Matrix d d ℂ}
    (hH : star H = H) : (gibbsOperator (β : ℂ) H).PosDef := by
  let A : Matrix d d ℂ := -((β : ℝ) : ℂ) • H
  have hA : star A = A := by
    simp [A, hH]
  let B : Matrix d d ℂ := NormedSpace.exp ((2 : ℂ)⁻¹ • A)
  have hB : star B = B := by
    exact (show Matrix.IsHermitian ((2 : ℂ)⁻¹ • A) by
      simpa [Matrix.IsHermitian, hA]).exp.eq
  have hBB : B * B = NormedSpace.exp A := by
    dsimp [B]
    rw [← Matrix.exp_add_of_commute]
    · congr 1
      module
    · exact Commute.refl _
  have hpsd : (NormedSpace.exp A).PosSemidef := by
    have hnonneg : 0 ≤ NormedSpace.exp A := by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
      refine ⟨B, ?_⟩
      change NormedSpace.exp A = star B * B
      rw [hB, hBB]
    exact Matrix.nonneg_iff_posSemidef.mp hnonneg
  apply hpsd.posDef_iff_isUnit.mpr
  exact Matrix.isUnit_exp A
end SYK
