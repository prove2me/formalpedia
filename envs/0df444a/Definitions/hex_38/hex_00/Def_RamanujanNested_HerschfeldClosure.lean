-- Prove2me | Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
-- name    : RamanujanNested_HerschfeldClosure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:53:22.105194+00:00
-- url     : https://prove2.me/theorems/3800fcf6-f4f7-47a3-9390-29bff21ffe2b
-- title:
--   Herschfeld Closure
-- statement:
--   Definitions and structural lemmas for Herschfeld Closure, from Flaman55 (Flaman55/RamanujanNestedRadicals; see pinned Apache-2.0 LICENSE and source headers)'s pinned Convergence and exact values of Ramanujan-type nested radicals development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
set_option autoImplicit true
@[expose] public section
namespace RamanujanNested
open Filter Topology
@[expose] public noncomputable def limitVal (N : ℝ) : ℝ := ⨆ i, truncRadical (classicalCoeff N) i
section Basic
end Basic
@[expose] public noncomputable def deficit (N : ℝ) : ℝ := N - limitVal N
end RamanujanNested


