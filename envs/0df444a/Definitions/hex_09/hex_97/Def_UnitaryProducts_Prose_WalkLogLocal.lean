-- Prove2me | Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
-- name    : UnitaryProducts_Prose_WalkLogLocal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:28:04.73015+00:00
-- url     : https://prove2.me/theorems/0997f7c3-c910-57c0-8d69-393dc7a2fa82
-- title:
--   Walk Log Local
-- statement:
--   Definitions and structural lemmas for Walk Log Local, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
namespace UnitaryProducts.Prose
section SpectralDistance
attribute [local instance] matrixCStarAlgebra
open UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end SpectralDistance
section CompactCalculus
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
end CompactCalculus
section IntegralDerivatives
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def walkLogFirstIntegral (V D : A) : A :=
  ∫ u : ℝ in (0 : ℝ)..1, walkLogResolvent V u * D * walkLogResolvent V u
def walkLogSecondIntegral (V D E : A) : A :=
  ∫ u : ℝ in (0 : ℝ)..1, walkLogResolvent V u * E * walkLogResolvent V u -
    (2 * u) • (walkLogResolvent V u * D * walkLogResolvent V u * D * walkLogResolvent V u)
end IntegralDerivatives
section IntegralCalculus
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end IntegralCalculus
section LocalBranch
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end LocalBranch
end UnitaryProducts.Prose


