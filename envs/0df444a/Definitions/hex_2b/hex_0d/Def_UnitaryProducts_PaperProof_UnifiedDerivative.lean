-- Prove2me | Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
-- name    : UnitaryProducts_PaperProof_UnifiedDerivative
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:18:50.866569+00:00
-- url     : https://prove2.me/theorems/2b0dd290-8e24-5f7a-ad39-187c6771be14
-- title:
--   Unified Derivative
-- statement:
--   Definitions and structural lemmas for Unified Derivative, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedDerivative.lean

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Corrector
section BanachSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
end BanachSpace
end UnitaryProducts.Corrector


