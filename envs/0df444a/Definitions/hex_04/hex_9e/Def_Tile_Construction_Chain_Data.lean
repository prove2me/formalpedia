-- Prove2me | Definitions.hex_04.hex_9e.Def_Tile_Construction_Chain_Data
-- name    : Tile_Construction_Chain_Data
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:20:53.62283+00:00
-- url     : https://prove2.me/theorems/049edf42-a29d-4714-a41f-2e1ded9afcd4
-- title:
--   Tile.Construction.Chain.Data
-- statement:
--   The chain from the Q6SER handoff to the PROBE6 launch: data and kernel checks.
--
--   Definition layer of module `Tile.Construction.Chain.Data` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Data.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4d.hex_7c.Def_Tile_Construction_Chain_DataCore
import Definitions.hex_cb.hex_ea.Def_Tile_Construction_Prefix_ReaderStock

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

/-- **The local route check of a step**: the piece followed by the first tile of
the next piece, from the local blockers. -/
def stepChk (k k' : CKind) : Bool :=
  stock.rawRouteCheck ((blkOf k k').map cellPos) ((chainTmpl k ++ [nxRel k k']).map ent)

end Tile.Construction.Chain.Chain


