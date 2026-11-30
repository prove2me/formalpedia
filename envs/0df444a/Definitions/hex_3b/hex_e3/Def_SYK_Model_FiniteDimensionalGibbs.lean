-- Prove2me | Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
-- name    : SYK_Model_FiniteDimensionalGibbs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:18.264588+00:00
-- url     : https://prove2.me/theorems/3be315c8-b12f-5bed-9455-ec928c126e2a
-- title:
--   Finite Dimensional Gibbs
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Gibbs, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean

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
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
namespace SYK
section FiniteDimensionalGibbs
variable {d : Type*} [Fintype d] [DecidableEq d]
@[expose] def IsDensityMatrix (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1
@[expose] noncomputable def expectation (ρ A : Matrix d d ℂ) : ℂ :=
  Matrix.trace (ρ * A)
@[expose] noncomputable def normalizedTrace (A : Matrix d d ℂ) : ℂ :=
  Matrix.trace A / (Fintype.card d : ℂ)
@[expose] noncomputable def gibbsOperator (z : ℂ) (H : Matrix d d ℂ) : Matrix d d ℂ :=
  NormedSpace.exp (-z • H)
@[expose] noncomputable def partitionFunction (z : ℂ) (H : Matrix d d ℂ) : ℂ :=
  Matrix.trace (gibbsOperator z H)
noncomputable def matrixTraceCLMComplex : Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℂ ℂ)
section PhysicalGibbs
@[expose] noncomputable def thermalDensity
    (β : NNReal) (H : Matrix d d ℂ) : Matrix d d ℂ :=
  ((partitionFunction (β : ℂ) H).re⁻¹ : ℝ) •
    gibbsOperator (β : ℂ) H
end PhysicalGibbs
section TraceExponentialDerivative
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def matrixTraceCLM : Matrix d d ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
end TraceExponentialDerivative
end FiniteDimensionalGibbs
end SYK


