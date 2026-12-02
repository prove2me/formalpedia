-- Prove2me | Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
-- name    : UnitaryProducts_PaperProof_SpinUniform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:38:22.115411+00:00
-- url     : https://prove2.me/theorems/2fd3127f-1312-5872-a999-70dca8676fc2
-- title:
--   Spin Uniform
-- statement:
--   Definitions and structural lemmas for Spin Uniform, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
def angleAxis (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  xz (Real.cos α) (-Real.sin α)
def stepAngle (ω ε : ℝ) : ℝ := Real.arctan (Real.tan ε / Real.sin (ω / 2))
def stepPhase (ω ε : ℝ) : ℝ := Real.arccos (Real.cos (ω / 2) * Real.cos ε)
end UnitaryProducts.PaperProof.Spin


