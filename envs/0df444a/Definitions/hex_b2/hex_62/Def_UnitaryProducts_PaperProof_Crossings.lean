-- Prove2me | Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
-- name    : UnitaryProducts_PaperProof_Crossings
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:36:13.220583+00:00
-- url     : https://prove2.me/theorems/b262f18e-8537-51c5-9ea9-316e9cf32acb
-- title:
--   Crossings
-- statement:
--   Definitions and structural lemmas for Crossings, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


