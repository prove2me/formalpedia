-- Prove2me | Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
-- name    : UnitaryProducts_Corrector_IntegratedComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:05:39.170029+00:00
-- url     : https://prove2.me/theorems/5256a75f-c0bd-5d0a-96b1-c308caab3949
-- title:
--   Integrated Comparison
-- statement:
--   Definitions and structural lemmas for Integrated Comparison, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/IntegratedComparison.lean

module
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Corrector Real Complex MeasureTheory
end UnitaryProducts


