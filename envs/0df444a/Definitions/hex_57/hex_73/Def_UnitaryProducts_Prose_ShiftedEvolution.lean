-- Prove2me | Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
-- name    : UnitaryProducts_Prose_ShiftedEvolution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:26:56.738383+00:00
-- url     : https://prove2.me/theorems/57732c0b-d6a9-5f59-b499-a37d244a4020
-- title:
--   Shifted Evolution
-- statement:
--   Definitions and structural lemmas for Shifted Evolution, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Paper


