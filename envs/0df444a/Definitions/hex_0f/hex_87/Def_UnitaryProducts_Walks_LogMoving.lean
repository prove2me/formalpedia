-- Prove2me | Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
-- name    : UnitaryProducts_Walks_LogMoving
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:18:29.164886+00:00
-- url     : https://prove2.me/theorems/0f87a2ff-d770-50dc-b1d7-ffc7eea559e6
-- title:
--   Log Moving
-- statement:
--   Definitions and structural lemmas for Log Moving, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogMoving.lean

module
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Set Complex Filter NormedSpace
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace Prose
end Prose
end UnitaryProducts


