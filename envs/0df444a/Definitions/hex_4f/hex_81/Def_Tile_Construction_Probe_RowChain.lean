-- Prove2me | Definitions.hex_4f.hex_81.Def_Tile_Construction_Probe_RowChain
-- name    : Tile_Construction_Probe_RowChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:56:22.4666+00:00
-- url     : https://prove2.me/theorems/4f81b4a1-0113-5445-b254-dae720ca8231
-- title:
--   Tile.Construction.Probe.RowChain
-- statement:
--   Two probe rows: the next row's cut at the end of the reset.
--
--   Definition layer of module `Tile.Construction.Probe.RowChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowChain.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_45.hex_8d.Def_Tile_Construction_Probe_Probe

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

/-- **The next probe row**: the PROBE6 driver at the flipped parity, one
generation up (its last station at `(0, 17, 0)`). -/
def nextDriver (p : Parity) : Driver 3 Label := (probeDriver p.flip).offset (pos 0 17 0)

/-- The parity index of a parity. -/
def parIdx : Parity → ℕ
  | .even => 0
  | .odd => 1

end Tile.Construction.Probe.RowChain


