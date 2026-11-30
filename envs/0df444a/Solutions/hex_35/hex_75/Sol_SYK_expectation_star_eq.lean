-- Prove2me | solution 1 for SYK.expectation_star_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:51.403141+00:00
-- url     : https://prove2.me/submissions/d12f0068-fb09-4a81-a84f-c5b4ededc90e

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

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
omit [DecidableEq d]
namespace SYK
theorem _root_.solution
    {ρ A : Matrix d d ℂ} (hρ : IsDensityMatrix ρ) (hA : star A = A) :
    star (expectation ρ A) = expectation ρ A := by
  rw [expectation, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
  change Matrix.trace (star A * star ρ) = Matrix.trace (ρ * A)
  have hsρ : star ρ = ρ := by
    change Matrix.conjTranspose ρ = ρ
    exact hρ.1.isHermitian.eq
  rw [hA, hsρ]
  exact Matrix.trace_mul_comm A ρ
end SYK
