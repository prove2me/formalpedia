-- Prove2me | Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
-- name    : UnitaryProducts_Prose_WalkComparisonJRS
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:15:58.443442+00:00
-- url     : https://prove2.me/theorems/ac9847ce-ecf1-50c1-b5d8-110154603caa
-- title:
--   Walk Comparison JRS
-- statement:
--   Definitions and structural lemmas for Walk Comparison JRS, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkComparisonJRS.lean

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open UnitaryProducts.Paper UnitaryProducts.Dressed
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
def walkJRSFirst (w : ℝ) : ℝ :=
  2 * (frameBound w - frameBound (w / 2) / 2) * walkLogSlope w
end UnitaryProducts.Prose


