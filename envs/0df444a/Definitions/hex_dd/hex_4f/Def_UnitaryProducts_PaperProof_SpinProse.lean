-- Prove2me | Definitions.hex_dd.hex_4f.Def_UnitaryProducts_PaperProof_SpinProse
-- name    : UnitaryProducts_PaperProof_SpinProse
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:37:53.807534+00:00
-- url     : https://prove2.me/theorems/dd4f7167-e125-54d3-b7e1-1ac7285bc78a
-- title:
--   Spin Prose
-- statement:
--   Definitions and structural lemmas for Spin Prose, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Real Matrix
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
end UnitaryProducts.PaperProof.Spin


