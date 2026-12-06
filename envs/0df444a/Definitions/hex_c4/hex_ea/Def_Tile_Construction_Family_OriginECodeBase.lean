-- Prove2me | Definitions.hex_c4.hex_ea.Def_Tile_Construction_Family_OriginECodeBase
-- name    : Tile_Construction_Family_OriginECodeBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:27:32.096215+00:00
-- url     : https://prove2.me/theorems/c4eabd25-3404-44f3-8e71-d789e79dcb9e
-- title:
--   Tile.Construction.Family.OriginECodeBase
-- statement:
--   Definitions of `Tile.Construction.Family.OriginECodeBase`.
--
--   Definition layer of module `Tile.Construction.Family.OriginECodeBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginECodeBase.lean

import Definitions.hex_f9.hex_28.Def_Tile_Construction_Family_OriginEProbeData_part12_cmd0987_1029
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Family.OriginECodeBase

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

open Tile.Checker.TreeStock

open Tile.Construction.Family.OriginEProbeData

/-- The native six-face row before spelling its glue labels. -/
def codedTileAt (i : Nat) : PhysicalTile 3 (Fin labelCount) :=
  ((nativeRowsTree.get? i).getD blankRow).toPhysical labelCount

def codedTile (i : Fin 17842) : PhysicalTile 3 (Fin labelCount) := codedTileAt i.val

end Tile.Construction.Family.OriginECodeBase


