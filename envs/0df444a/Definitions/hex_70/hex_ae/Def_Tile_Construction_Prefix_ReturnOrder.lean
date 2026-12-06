-- Prove2me | Definitions.hex_70.hex_ae.Def_Tile_Construction_Prefix_ReturnOrder
-- name    : Tile_Construction_Prefix_ReturnOrder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:00.464395+00:00
-- url     : https://prove2.me/theorems/70aebc58-e8da-4d04-8570-171dd5ce6da1
-- title:
--   Tile.Construction.Prefix.ReturnOrder
-- statement:
--   The original return flatMap as one source-indexed schedule.
--
--   Definition layer of module `Tile.Construction.Prefix.ReturnOrder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnOrder.lean

import Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp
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

namespace Tile.Construction.Prefix.ReturnOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ResetReceivers

/-- Raw index at which the source inserts its one downward bridge. -/
def crossing (w : Bool) : Nat := if w then 11 else 7

theorem crossing_lt (w : Bool) : crossing w<(returnPoints true w).length := by
  cases w <;> decide

/-- There are two extra cells beyond the raw path: the bridge and final LO. -/
abbrev Count (w : Bool) := (returnPoints true w).length+2

/-- Source order specialized to arbitrary path/bridge/LO payloads. -/
def ordered {α : Type} (w : Bool) (path : Fin (returnPoints true w).length → α)
    (bridge lo : α) (j : Fin (Count w)) : α :=
  if hj : j.val≤crossing w then path ⟨j.val,lt_of_le_of_lt hj (crossing_lt w)⟩
  else if j.val=crossing w+1 then bridge
  else if hj : j.val<(returnPoints true w).length+1 then path ⟨j.val-1,by omega⟩
  else lo

/-- Exact source path cell indexed independently of the conditional bridge. -/
def pathCell (s : State) (b : Bool) (i : PathIndex s b) := roleCell (pathRole s b i)

/-- Bridge payload; it is used in the schedule only at the witnessed crossing. -/
def bridgeCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  ((returnBridge true s b).1,nativeReturnTile true s b (returnBridge true s b).1
      (returnBridge true s b).2)

/-- One continuous order for the original return source and final patched LO. -/
def move (s : State) (b : Bool) (j : Fin (Count (step s b).1)) :=
  ordered (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b) j

theorem crossing_room (w : Bool) : crossing w+2<(returnPoints true w).length := by
  cases w <;> decide

theorem crossing_iff (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true ↔ i.val=crossing w := by
  cases w <;> decide

theorem not_crossing (w : Bool) (i : Fin (returnPoints true w).length)
    (h : i.val≠crossing w) : crossesDown true w i=false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  exact h ((crossing_iff w i).mp hc)

/-- Every adjacent schedule pair chooses its actual semantic source edge.
The two bridge indices are separate, and the final edge retains LO. -/
def edgeAt (s : State) (b : Bool) (k : Fin (Count (step s b).1-1)) : Edge s b := by
  have hc := crossing_room (step s b).1
  have hk := k.isLt
  simp only [Count] at hk
  by_cases h0 : k.val<crossing (step s b).1
  · exact .ordinary ⟨k.val,by omega⟩
      (by change k.val+1<(returnPoints true (step s b).1).length; omega)
      (not_crossing (step s b).1 _ (by change k.val≠crossing (step s b).1; omega))
  · by_cases h1 : k.val=crossing (step s b).1
    · exact .intoBridge ⟨k.val,by omega⟩ ((crossing_iff (step s b).1 _).mpr h1)
    · by_cases h2 : k.val=crossing (step s b).1+1
      · exact .outOfBridge ⟨crossing (step s b).1,by omega⟩
          ((crossing_iff (step s b).1 _).mpr rfl)
          (by change crossing (step s b).1+1<(returnPoints true (step s b).1).length; omega)
      · by_cases h3 : k.val<(returnPoints true (step s b).1).length
        · exact .ordinary ⟨k.val-1,by omega⟩
            (by change k.val-1+1<(returnPoints true (step s b).1).length; omega)
            (not_crossing (step s b).1 _ (by change k.val-1≠crossing (step s b).1; omega))
        · exact .toLo ⟨(returnPoints true (step s b).1).length-1,by omega⟩
            (by change (returnPoints true (step s b).1).length-1+1=(returnPoints true
                    (step s b).1).length; omega)

/-- Geometry-only projection of the exact ordered source, including bridge and LO. -/
def point (w : Bool) : Fin (Count w) → Position 3 :=
  ordered w (pathPos w) (pos 5 (sourceStoreY w) 3)
    (northShift (sourceStoreY w) (pos 7 1 0))

/-- The preceding store/double prefix stays west, at the decision fork, or
below the return plane. This geometric predicate will be proved for each entrance. -/
def Before (q : Position 3) : Prop := q 0≤2 ∨ q 0=31 ∨ q 2<0

/-- Exact occupied prefix of the shared source order. -/
def occupied (base : Finset (Position 3)) (w : Bool) (n : Nat) : Finset (Position 3) :=
  base ∪ (Finset.univ.filter (fun i : Fin (Count w) => i.val<n)).image (point w)

def rawIn (w tail : Bool) (i : Fin (returnPoints true w).length) : Direction 3 :=
  if tail && i.val=0 then zm else toward (returnPoint true w i) (predecessor true w i)

def rawOut (w : Bool) (i : Fin (returnPoints true w).length) : Direction 3 :=
  toward (returnPoint true w i) (successor true w i)

/-- Input face in source order, preserving the changed tail entrance. -/
def incoming (w tail : Bool) : Fin (Count w) → Direction 3 :=
  ordered w (rawIn w tail) yp xm

/-- Output face of each active source move; the LO endpoint value is unused. -/
def outgoing (w : Bool) : Fin (Count w) → Direction 3 :=
  ordered w (rawOut w) ym zp

/-- The pre-existing parent at the direct store or tail double entrance. -/
def parent (w tail : Bool) : Position 3 :=
  if tail then pos 3 (sourceStoreY w+1) (-1) else pos 2 (sourceStoreY w+1) 0

end Tile.Construction.Prefix.ReturnOrder


