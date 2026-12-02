-- Prove2me | Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
-- name    : UnitaryProducts_Prose_RoundedClockQuarter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:58.886194+00:00
-- url     : https://prove2.me/theorems/f57d59f1-eb14-5fce-adfe-1018dc4b431d
-- title:
--   Rounded Clock Quarter
-- statement:
--   Definitions and structural lemmas for Rounded Clock Quarter, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Set MeasureTheory Real
noncomputable section
namespace UnitaryProducts.Paper
open UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitStepsProse
end UnitStepsProse
end UnitaryProducts.Paper


