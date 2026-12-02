-- Prove2me | Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
-- name    : UnitaryProducts_Evolution_PartitionIndependent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:56.537485+00:00
-- url     : https://prove2.me/theorems/eaeaaa9a-a79b-5aa5-85f6-41b5616095a0
-- title:
--   Partition Independent
-- statement:
--   Definitions and structural lemmas for Partition Independent, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PartitionIndependent.lean

module
public import Mathlib.Analysis.Normed.Module.Dual
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


