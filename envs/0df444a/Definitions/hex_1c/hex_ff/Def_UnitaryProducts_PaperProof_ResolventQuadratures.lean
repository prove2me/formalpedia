-- Prove2me | Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
-- name    : UnitaryProducts_PaperProof_ResolventQuadratures
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:59.114881+00:00
-- url     : https://prove2.me/theorems/1cff302a-4d11-5c55-87ac-e4827a5e0fdd
-- title:
--   Resolvent Quadratures
-- statement:
--   Definitions and structural lemmas for Resolvent Quadratures, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
namespace UnitaryProducts.PaperProof
def radius (w v : ℝ) : ℝ := Real.cos (w / 4) ^ 2 + v ^ 2 * Real.sin (w / 4) ^ 2
end UnitaryProducts.PaperProof


