-- Prove2me | Definitions.hex_fb.hex_ad.Def_Tile_Construction_Passes_Delay_LoRoute
-- name    : Tile_Construction_Passes_Delay_LoRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:23:26.32562+00:00
-- url     : https://prove2.me/theorems/fbad92f5-df12-4a75-a192-36c38c0975fd
-- title:
--   Tile.Construction.Passes.Delay.LoRoute
-- statement:
--   The shared LO tail after the native DELAY return path. Receiver exclusion.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.LoRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/LoRoute.lean

import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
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

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

/-- Internal LO receiver wires (levels 0, 1, 2); the launch wire at level 3
is excluded. These state keys deliberately forget the source transition. -/
def isLoInternal : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.lo _ _ k) => decide (k < 3)
  | _ => false

def NoLoInternal (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isLoInternal g = true → t e ≠ some g

/-- The odd shared LO receiver in its patched native form. -/
def oddLoMove (μ : Mode) (next : DState) : PhysicalMove 3 Label :=
  (pos 7 1 0, tile2 xm (.north μ (.lo .odd next 0))
    xp (.guide μ .odd next .entrance))

/-- One odd or three even LO cells connect the return path to the guide. -/
def loCount : Parity → Nat | .even => 3 | .odd => 1

def loMove (μ : Mode) (p : Parity) (next : DState) (i : Fin (loCount p)) :
    PhysicalMove 3 Label :=
  (pos (8 - (loCount p : Int) + i.val) 1 0,
    tile2 xm (.north μ (.lo p next i.val)) xp
      (if i.val+1 < loCount p then .north μ (.lo p next (i.val+1))
       else .guide μ p next .entrance))

/-- Patched LO tail in its source order. -/
def loPiece (μ : Mode) (p : Parity) (next : DState) : List (PhysicalMove 3 Label) :=
  (List.finRange (loCount p)).map (loMove μ p next)

def loNat (μ : Mode) (p : Parity) (next : DState) (k : Nat) :
    PhysicalMove 3 Label :=
  loMove μ p next ⟨k % loCount p, Nat.mod_lt _ (by cases p <;> decide)⟩

theorem returnPoints_positive (p : Parity) (w : Bool) :
    0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

/-- The terminal source index, independent of generated row identifiers. -/
def lastReturnIndex (p : Parity) (w : Bool) : Fin (returnPoints p w).length :=
  ⟨(returnPoints p w).length - 1, by have := returnPoints_positive p w; omega⟩

/-- Occupied sites after a physical prefix, used for the LO boundary cut. -/
def occupiedAfter (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  xs.foldl (fun acc x => insert x.1 acc) A

end Tile.Construction.Passes.Delay.LoRoute


