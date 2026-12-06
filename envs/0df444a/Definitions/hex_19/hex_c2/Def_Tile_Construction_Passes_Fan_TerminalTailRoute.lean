-- Prove2me | Definitions.hex_19.hex_c2.Def_Tile_Construction_Passes_Fan_TerminalTailRoute
-- name    : Tile_Construction_Passes_Fan_TerminalTailRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:29:25.227483+00:00
-- url     : https://prove2.me/theorems/19c2d24b-0b17-432e-b124-269368fd3e36
-- title:
--   Tile.Construction.Passes.Fan.TerminalTailRoute
-- statement:
--   The bounded terminal suffix route consumed by nativeStorePiece_route.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.TerminalTailRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/TerminalTailRoute.lean

import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
import Definitions.hex_9e.hex_e1.Def_Tile_Construction_Passes_Fan_TerminalTail

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTailRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalTailReceivers

open Tile.Construction.Passes.Fan.TerminalTail

/-- Source prefix before the third terminal tile. -/
def initial (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  insert (Tile.Construction.Passes.Fan.TerminalSecond.currentMove p s b).1
    (Tile.Construction.Passes.Fan.TerminalSecond.occupied p s b)

/-- Earlier suffix rows are added to the source store prefix. -/
def occupied (p : Parity) (s : State) (b : Bool) (k : Nat) : Finset (Position 3) :=
  initial p s b ∪ (Finset.range k).image (fun j => (currentMove p s b j).1)

end Tile.Construction.Passes.Fan.TerminalTailRoute


