-- Prove2me | Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
-- name    : UnitaryProducts_PaperProof_TightFTC
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:08:05.246088+00:00
-- url     : https://prove2.me/theorems/9520b164-e5be-565a-9e53-5d9101c9c784
-- title:
--   Tight FTC
-- statement:
--   Definitions and structural lemmas for Tight FTC, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
namespace UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
end UnitaryProducts.PaperProof


