-- Prove2me | Definitions.hex_6a.hex_a2.Def_Tile_Construction_Family_FChainStems
-- name    : Tile_Construction_Family_FChainStems
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:08:11.891007+00:00
-- url     : https://prove2.me/theorems/6aa21841-4f4b-59fb-942a-dd72dd3a1d8b
-- title:
--   Tile.Construction.Family.FChainStems
-- statement:
--   Family `f` against the four private CHAIN heads: the stem predicate and its leaf tactic.
--
--   Definition layer of module `Tile.Construction.Family.FChainStems` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FChainStems.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads)

/-- The private CHAIN heads. -/
abbrev H : List String := chainHeads

/-- `ℓ` has a literal prefix separated from every CHAIN head. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

/-- `ℓ` begins with a literal stem separated from every CHAIN head. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p H ∧ ℓ = p ++ rest

end Tile.Construction.Family.FChain


