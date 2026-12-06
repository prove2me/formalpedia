-- Prove2me | Definitions.hex_79.hex_f7.Def_Tile_Construction_Probe_RowFrame
-- name    : Tile_Construction_Probe_RowFrame
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:08:43.844225+00:00
-- url     : https://prove2.me/theorems/79f7732c-4f84-4502-a2dc-4524766520cf
-- title:
--   Tile.Construction.Probe.RowFrame
-- statement:
--   Absolute coordinate frames for the probe rows.
--
--   Definition layer of module `Tile.Construction.Probe.RowFrame` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowFrame.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_45.hex_8d.Def_Tile_Construction_Probe_Probe

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

/-- The tail after the initial true bit in generation `k`. -/
def probeTail (ds : List Bool) (k : ℕ) : List Bool :=
  (probeWord (rowWord ds k)).tail

/-- Row zero is even; each reset flips the probe parity. -/
def rowParity : ℕ → Parity
  | 0 => .even
  | k + 1 => (rowParity k).flip

/-- Absolute template offset of row `k`. The positive horizontal tail length
compensates the driver's negative pitch; the generation rises by seventeen. -/
def rowOffset (n m : ℕ) (ds : List Bool) (k : ℕ) : Position 3 :=
  pos (32 * ((n : ℤ) - m + (probeTail ds k).length)) (17 * ((k : ℤ) + 1)) (-14)

/-- Probe driver in the absolute frame inherited from the chain. -/
def rowDriver (n m : ℕ) (ds : List Bool) (k : ℕ) : Driver 3 Label :=
  (probeDriver (rowParity k)).offset (rowOffset n m ds k)

end Tile.Construction.Probe.RowFrame


