-- Prove2me | Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
-- name    : UnitaryProducts_Prose_FinalSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:55.275663+00:00
-- url     : https://prove2.me/theorems/1736ce27-d81f-56d7-8296-7ddec507c41a
-- title:
--   Final Steps
-- statement:
--   Definitions and structural lemmas for Final Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FinalSteps.lean

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
end UnitaryProducts.Prose


