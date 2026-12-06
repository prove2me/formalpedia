-- Prove2me | Definitions.hex_7d.hex_d4.Def_Tile_Construction_Probe_Instance
-- name    : Tile_Construction_Probe_Instance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:36:30.571533+00:00
-- url     : https://prove2.me/theorems/7dd45506-2da0-517d-84cb-7500c7670571
-- title:
--   Tile.Construction.Probe.Instance
-- statement:
--   One whole PROBE6 pass from a checked seed.
--
--   Definition layer of module `Tile.Construction.Probe.Instance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Probe_Instance_seed_check`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Instance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_28.hex_dd.Def_Tile_Construction_Probe_InstanceEarly
import Theorems.hex_2e.hex_75.Thm_Tile_Construction_Probe_Instance_seed_check

set_option autoImplicit false

namespace Tile.Construction.Probe.Instance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf)

/-- **The PROBE6 instance system**: the Q6SER / PROBE6 stock at temperature
one, all strengths one, seeded with `probeSeedCells`. -/
def probeSystem : System 3 Label :=
  systemOfCheckedSeed (physics labelCount) tileSet _ _ seed_check

end Tile.Construction.Probe.Instance


