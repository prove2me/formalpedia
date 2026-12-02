-- Prove2me | Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
-- name    : UnitaryProducts_PaperProof_PrincipalLog
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:21:43.304431+00:00
-- url     : https://prove2.me/theorems/c3230715-3443-504e-8601-b32404a51081
-- title:
--   Principal Log
-- statement:
--   Definitions and structural lemmas for Principal Log, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrincipalLog.lean

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
end UnitaryProducts.PaperProof


