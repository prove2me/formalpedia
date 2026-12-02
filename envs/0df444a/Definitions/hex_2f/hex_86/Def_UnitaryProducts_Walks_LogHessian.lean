-- Prove2me | Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
-- name    : UnitaryProducts_Walks_LogHessian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:18:02.637376+00:00
-- url     : https://prove2.me/theorems/2f86762e-daef-5cfa-b03c-84ba0027277b
-- title:
--   Log Hessian
-- statement:
--   Definitions and structural lemmas for Log Hessian, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts
def walkLogSlope (w : ℝ) : ℝ :=
  1 + w ^ 2 * (frameBound w - frameBound (w / 2) / 2)
section Resolvent
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def walkLogResolvent (V : A) (t : ℝ) : A := Ring.inverse (1 + t • (V - 1))
end Resolvent
section SpectralResolvent
attribute [local instance] matrixCStarAlgebra
end SpectralResolvent
namespace Prose
end Prose
section LogIntegral
open MeasureTheory Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def walkLogIntegral (V : 𝕄) : 𝕄 :=
  ∫ t : ℝ in (0 : ℝ)..1, (V - 1) * walkLogResolvent V t
end LogIntegral
section CenteredBranch
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end CenteredBranch
section CompactDifferentiation
open MeasureTheory Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
end CompactDifferentiation
section PathDerivatives
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end PathDerivatives
section HessianIdentity
open Filter
open scoped Topology
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end HessianIdentity
section IntegralEstimate
open MeasureTheory
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end IntegralEstimate
section FinalEstimate
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end FinalEstimate
end UnitaryProducts


