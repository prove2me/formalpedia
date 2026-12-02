-- Prove2me | Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
-- name    : UnitaryProducts_Prose_UnitStepsWalks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:27:26.864733+00:00
-- url     : https://prove2.me/theorems/287e579a-8304-50da-9754-63d106bec026
-- title:
--   Unit Steps Walks
-- statement:
--   Definitions and structural lemmas for Unit Steps Walks, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
section Blocks
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end Blocks
section Spectral
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end Spectral
section MatrixPaths
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end MatrixPaths
section OpenTurn
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end OpenTurn
section OpenTurnExistence
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end OpenTurnExistence
section LocalOpenTurn
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end LocalOpenTurn
section BlockSeries
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end BlockSeries
section LocalResolvent
attribute [local instance] matrixCStarAlgebra
open UnitaryProducts.Paper
open scoped Pointwise
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end LocalResolvent
section WalkDiagonalBound
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end WalkDiagonalBound
section TermwiseDerivative
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end TermwiseDerivative
section ThreeRows
open UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end ThreeRows
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


