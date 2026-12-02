-- Prove2me | Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
-- name    : UnitaryProducts_Prose_ChainSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:24.91885+00:00
-- url     : https://prove2.me/theorems/3af6805e-71b8-59f3-a380-e3dcd7d62e2a
-- title:
--   Chain Steps
-- statement:
--   Definitions and structural lemmas for Chain Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
end UnitaryProducts.Prose


