-- Prove2me | Definitions.hex_a6.hex_0b.Def_Tile_Construction_Return_RetSep
-- name    : Tile_Construction_Return_RetSep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:34:44.120326+00:00
-- url     : https://prove2.me/theorems/a60b6d97-d5c6-4494-a8b6-a82fbbd7f456
-- title:
--   Tile.Construction.Return.RetSep
-- statement:
--   Consecutive keyed returns are disjoint; the return's `y`-band.
--
--   Definition layer of module `Tile.Construction.Return.RetSep` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetSep.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d5.hex_cc.Def_Tile_Construction_Passes_Out_BtermLiftJ

set_option autoImplicit false

namespace Tile.Construction.Return.RetSep

open Tile.Construction.Passes.Out.BtermLiftJ

/-- The cells at shift `sh (m+1)`: tail, first segment, and the station head `(0, 2, 0)`. -/
def G0 : List Pt := tailC ++ segC .first ++ [(0, 2, 0)]

/-- The middle segment's cells (shift `sh k`, `1 ≤ k ≤ m`). -/
def G1 : List Pt := segC .middle

/-- The head path and LU (shift `sh 0`). -/
def G2 : List Pt := headC

end Tile.Construction.Return.RetSep


