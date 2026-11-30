-- Prove2me | Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
-- name    : RamanujanNested_UnboundedChain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:52:54.946172+00:00
-- url     : https://prove2.me/theorems/6399bcba-729c-4379-9b3a-d4208df883e8
-- title:
--   Unbounded Chain
-- statement:
--   Definitions and structural lemmas for Unbounded Chain, from Flaman55 (Flaman55/RamanujanNestedRadicals; see pinned Apache-2.0 LICENSE and source headers)'s pinned Convergence and exact values of Ramanujan-type nested radicals development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
set_option autoImplicit true
@[expose] public section
namespace RamanujanNested
@[expose] public noncomputable def classicalCoeff (N : ℝ) (k : ℕ) : ℝ := N + (k : ℝ) - 2
open Filter Topology
end RamanujanNested


