-- Prove2me | Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
-- name    : RamanujanNested_LinearChainTight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:55:17.508981+00:00
-- url     : https://prove2.me/theorems/dc5a14ec-2e61-47f0-b4fb-c9028fbaa2fb
-- title:
--   Linear Chain Tight
-- statement:
--   Definitions and structural lemmas for Linear Chain Tight, from Flaman55 (Flaman55/RamanujanNestedRadicals; see pinned Apache-2.0 LICENSE and source headers)'s pinned Convergence and exact values of Ramanujan-type nested radicals development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
set_option autoImplicit true
@[expose] public section
namespace RamanujanNested
@[expose] public noncomputable def tightShift (m : ℝ) : ℝ := (Real.sqrt (5 * m ^ 2 + 4) - 3 * m) / 2
open Filter Topology
end RamanujanNested


