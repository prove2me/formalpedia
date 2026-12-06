-- Prove2me | Definitions.hex_be.hex_cf.Def_Tile_Construction_Passes_Fup_Base_grp
-- name    : Tile_Construction_Passes_Fup_Base_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:49:46.641571+00:00
-- url     : https://prove2.me/theorems/becf7dff-c6b0-4dee-9411-c38e407a73e8
-- title:
--   Passes.Fup.Base and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Lift.CopyFamily`, `Tile.Construction.Passes.Fup.Base`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/CopyFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Base.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8c.hex_22.Def_Tile_Construction_Travel_TrvRoute
import Definitions.hex_47.hex_14.Def_Tile_Construction_Passes_Lift_Lift1RouteJBase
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

abbrev Pass := Fin 2

abbrev Mode := Bool

def passNumber (j : Pass) : Nat := j.val + 2

def passName (j : Pass) : String := "LFT." ++ toString (passNumber j)

def passKey (j : Pass) : String := "LFT" ++ toString (passNumber j)

def modeName (mu : Mode) : String := if mu then "T" else "D"

def modeSpell (mu : Mode) (s : String) : String := s ++ "~" ++ modeName mu

/-- LFT1.END.LFT1D is an identity Mealy state on both input bits. Using it
as a geometry template keeps all bit-dependent station branches exact. -/
def identityState : State := ⟨0, by decide⟩

@[simp] theorem identity_step (b : Bool) :
    step identityState b = identityState := by cases b <;> decide

/-- Replace only the source driver's private state and key tokens. This
does not select a tile by ordinal or inspect the frozen stock. -/
def copyBaseSpell (j : Pass) (s : String) : String :=
  (s.replace "LFT1.END.LFT1D" (passName j)).replace "LFT1D" (passKey j)

def copySpell (j : Pass) (mu : Mode) (s : String) : String :=
  modeSpell mu (copyBaseSpell j s)

def copyTile (j : Pass) (mu : Mode) (t : PhysicalTile 3 String) :
    PhysicalTile 3 String :=
  fun d => (t d).map (copySpell j mu)

def copyStationPiece (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : List Move :=
  (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p identityState b).map
    fun (q, t) => (q, copyTile j mu t)

/-- Source `launch_for("lft",...)` after LFT.2; LFT.3 launches TRAVEL
in the same D/T mode at opposite parity. -/
def nextLaunch (p : Parity) (j : Pass) (mu : Mode) : String :=
  if j.val = 0 then
    modeSpell mu <|
      "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
      paritySpell p.flip ++ ":kLFT.3,3]]]"
  else
    Tile.Construction.Travel.TrvRoute.trvLaunch p.flip
      (if mu then .T else .D)

def setLastLaunch : List Move → String → List Move
  | [], _ => []
  | [m], launch => [(m.1, setFace m.2 zp (some launch))]
  | m :: rest, launch => m :: setLastLaunch rest launch

def shearedStationPiece (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : List Move :=
  shearMoves (copyStationPiece p j mu b)

/-- One ordered generic copy pass, with the source applying shear after
concatenating its station sequence and keyed route. -/
def orderedPass (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) : List Move :=
  let stations := (bits.zipIdx).flatMap fun (b, i) =>
    (copyStationPiece p j mu b).map fun (q, t) =>
      (pos (q 0 + 32 * (i : Int)) (q 1) (q 2), t)
  let n : Nat := bits.length
  let route := (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p .D n).map
    fun (q, t) => (q, copyTile j mu t)
  stations ++ setLastLaunch route (nextLaunch p j mu)

def shearedPass (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) : List Move :=
  shearMoves (orderedPass p j mu bits)

/-- The R4 source stock enumerates one leading `1`, then at most two free
bits, padding the rest by zero.  The duplicate Boolean parameters at short
lengths are harmless: `Family` takes the image of the resulting tiles. -/
def sourceBits (n : Fin 5) (u v : Bool) : List Bool :=
  match n.val with
  | 0 => [true]
  | 1 => [true, u]
  | 2 => [true, u, v]
  | 3 => [true, u, v, false]
  | _ => [true, u, v, false, false]

abbrev WordIndex :=
  Sigma fun q : Parity × Pass × Mode × Fin 5 × Bool × Bool =>
    Fin (shearedPass q.1 q.2.1 q.2.2.1
      (sourceBits q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)).length

opaque wordIndexFintype : Fintype WordIndex := inferInstance

def copyFamily : Tile.Construction.Family.Family String where
  Index := WordIndex
  fintype := wordIndexFintype
  gen i := ((shearedPass i.1.1 i.1.2.1 i.1.2.2.1
    (sourceBits i.1.2.2.2.1 i.1.2.2.2.2.1 i.1.2.2.2.2.2)).getD
      i.2.val (pos 0 0 0, fun _ => none)).2

def lftFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union lift1Family copyFamily

end Tile.Construction.Passes.Lift.CopyFamily



end

-- source: Tile.Construction.Passes.Fup.Base
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab tag dirG)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR tagR dirR)

/-- The copy driver's state: `Tile.Construction.Passes.Lift.CopyFamily.identityState` (an identity
transition on both bits). -/
abbrev idS : State := 0

/-- Typed labels of the FUP pass-`0` stock. -/
abbrev FLab := GLab ⊕ GR

/-- A station label of the context `(p, idS, b)`. -/
def stL (p : Parity) (b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    FLab := .inl (tag p idS b l)

/-- A route label of parity `p` (the route's `reset-start` is the station's `reset`). -/
def rtL (p : Parity) (l : LR) : FLab :=
  if l = .resetStart then .inl (tag p idS false .reset) else .inr (tagR p .D l)

/-- The receiving face of a label. -/
def dirFL : FLab → Direction 3
  | .inl g => dirG g
  | .inr r => dirR r

end Tile.Construction.Passes.Fup.TemplateTables



end


