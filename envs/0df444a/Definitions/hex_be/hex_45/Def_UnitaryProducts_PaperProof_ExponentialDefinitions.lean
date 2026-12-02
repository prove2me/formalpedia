-- Prove2me | Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
-- name    : UnitaryProducts_PaperProof_ExponentialDefinitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:58.488839+00:00
-- url     : https://prove2.me/theorems/be4516d6-8cc7-5df2-a552-8dd23f6cb2b5
-- title:
--   Exponential Definitions
-- statement:
--   Definitions and structural lemmas for Exponential Definitions, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExponentialDefinitions.lean

module
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.PaperProof UnitStepsProse
end UnitaryProducts.Paper


