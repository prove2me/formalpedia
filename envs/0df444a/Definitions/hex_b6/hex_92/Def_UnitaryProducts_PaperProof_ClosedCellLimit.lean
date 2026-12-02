-- Prove2me | Definitions.hex_b6.hex_92.Def_UnitaryProducts_PaperProof_ClosedCellLimit
-- name    : UnitaryProducts_PaperProof_ClosedCellLimit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:31:43.320307+00:00
-- url     : https://prove2.me/theorems/b6924686-c631-5a3f-9032-694ccc885e1a
-- title:
--   Closed Cell Limit
-- statement:
--   Definitions and structural lemmas for Closed Cell Limit, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellLimit.lean

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Real Set Filter MeasureTheory
open UnitaryProducts.Corrector
open scoped Topology
noncomputable section
namespace UnitaryProducts.PaperProof
end UnitaryProducts.PaperProof


