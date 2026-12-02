-- Prove2me | Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
-- name    : UnitaryProducts_Approximation_VariationRegulated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:08:29.732432+00:00
-- url     : https://prove2.me/theorems/3f1fec3a-2110-5a7a-a788-3cdfe51e697e
-- title:
--   Variation Regulated
-- statement:
--   Definitions and structural lemmas for Variation Regulated, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


