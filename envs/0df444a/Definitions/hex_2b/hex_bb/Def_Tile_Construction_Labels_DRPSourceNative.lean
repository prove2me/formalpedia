-- Prove2me | Definitions.hex_2b.hex_bb.Def_Tile_Construction_Labels_DRPSourceNative
-- name    : Tile_Construction_Labels_DRPSourceNative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:44:52.030432+00:00
-- url     : https://prove2.me/theorems/2bbb3b42-593f-47a8-a1c2-8840267c94c7
-- title:
--   Tile.Construction.Labels.DRPSourceNative
-- statement:
--   The source `drp.stock` calls `seam.native_and_guide` with a one-state.
--
--   Definition layer of module `Tile.Construction.Labels.DRPSourceNative` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/DRPSourceNative.lean

import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Labels.DRPSourceNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

def nativeLabel (g : Label) : String :=
  ((labelSpell g).replace "PROBE6.BAD" "DRP.c").replace
    "c43-r1-" "c43-r1-DRP:"

def nativePiece (p b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  (Tile.Construction.Prefix.ProbeStation.nativePiece p .bad b).map
    fun (q, t) => (q, GlueLift.liftTile nativeLabel t)

def nativeTiles (p b : Bool) : List (PhysicalTile 3 String) :=
  (nativePiece p b).map Prod.snd

end Tile.Construction.Labels.DRPSourceNative


