-- Prove2me | Definitions.hex_f3.hex_68.Def_Tile_Construction_Prefix_StationRoute_part2
-- name    : Tile_Construction_Prefix_StationRoute_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:41:03.716902+00:00
-- url     : https://prove2.me/theorems/f368c9e2-6563-5d09-968f-dab1fe3a0feb
-- title:
--   Tile.Construction.Prefix.StationRoute (part 2)
-- statement:
--   Typed odd-station route faces: designated input, output, and nothing else.
--
--   Part 2 of the definition layer of module `Tile.Construction.Prefix.StationRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports its five embedded parts, which carry the proofs of the theorems it cites inside the definition layer (declarations with the suffix `_defemb`), instead of importing the theorem statements.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean

import Definitions.hex_da.hex_3b.Def_Tile_Construction_Prefix_StationRoute_part2_emb5

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

/-- The checked output direction of occurrence `k` (junk past the fork). -/
noncomputable def outDir (s : State) (b : Bool) (k : ℕ) : Direction 3 :=
  if h : k + 1 < (route s b).length then Classical.choose (step_exists_defemb s b k h) else xm

/-- The designated input of occurrence `k`: `zm` at the LU, else the face
opposite the previous occurrence's checked output. -/
noncomputable def inDir (s : State) (b : Bool) : ℕ → Direction 3
  | 0 => zm
  | k + 1 => (outDir s b k).opposite

end Tile.Construction.Prefix.StationRoute


