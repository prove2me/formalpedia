-- Prove2me | Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
-- name    : RamanujanNested_LinearChain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:53:27.414579+00:00
-- url     : https://prove2.me/theorems/073c0b1a-afcf-4931-abd9-47ca13fdad4f
-- title:
--   Linear Chain
-- statement:
--   Definitions and structural lemmas for Linear Chain, from Flaman55 (Flaman55/RamanujanNestedRadicals; see pinned Apache-2.0 LICENSE and source headers)'s pinned Convergence and exact values of Ramanujan-type nested radicals development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
set_option autoImplicit true
@[expose] public section
namespace RamanujanNested
@[expose] public noncomputable def linearCoeff (m N : ℝ) (k : ℕ) : ℝ := N + m * ((k : ℝ) - 2)
open Filter Topology
end RamanujanNested


