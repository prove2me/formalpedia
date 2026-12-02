-- Prove2me | Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
-- name    : UnitaryProducts_PaperProof_SpinRemainders
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:37:59.07415+00:00
-- url     : https://prove2.me/theorems/35684a6a-a11c-5487-90ca-39031100e972
-- title:
--   Spin Remainders
-- statement:
--   Definitions and structural lemmas for Spin Remainders, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinRemainders.lean

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Real Set Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator
namespace UnitaryProducts.PaperProof.Spin
end UnitaryProducts.PaperProof.Spin


