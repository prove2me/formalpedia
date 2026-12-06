-- Prove2me | Definitions.hex_3d.hex_00.Def_Tile_Construction_Passes_Delay_NorthSpelling
-- name    : Tile_Construction_Passes_Delay_NorthSpelling
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:17.879696+00:00
-- url     : https://prove2.me/theorems/3d000bf9-2afc-4976-bbfd-93fc0593648e
-- title:
--   Tile.Construction.Passes.Delay.NorthSpelling
-- statement:
--   Exact source spelling of operational DELAY north17 station ports.  A native.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.NorthSpelling` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/NorthSpelling.lean

import Definitions.hex_5e.hex_fe.Def_Tile_Construction_Passes_Delay_WestSpelling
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

namespace Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell)

def transitionTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ sourceStateName tr.parity tr.current ++
    "," ++ bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++
    "," ++ sourceStateName tr.parity tr.next

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def portSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n.val ++ "]"
  | .bi p s => northBase <|
      "bi[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .cp p s => northBase <|
      "cp[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def spell (μ : Mode) (g : NorthPort) : String :=
  portSpell g ++ "~" ++ modeSpell μ

/-- Source `drv.key_of_final` has 19 distinct dormant strings. The generated
station family constructs `.dormant s` only when `keyOf s = .dormant`;
the non-dormant fallback below is outside that image. -/
def resetTokenSpell : ResetToken → String
  | .live key => Tile.Construction.Passes.Delay.WestSpelling.keySpell key
  | .dormant state =>
      match Tile.Construction.Passes.Delay.StateView.view state with
      | .output phase first held false =>
          if held then "DLYdormantFZ"
          else "DLYdormant" ++ toString phase.val ++
            (if first then "F" else "")
      | _ => "INVALID-DORMANT-STATE"

def resetStartSpell (μ : Mode) (p : Parity) (key : ResetToken) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
    resetTokenSpell key ++ "]~" ++ modeSpell μ

def guidePortSpell (μ : Mode) (p : Parity) (next : DState) :
    GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.StateView.stateName next ++ "]~" ++ modeSpell μ
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.StateView.stateName next ++ "," ++ toString i.val ++
      "]~" ++ modeSpell μ
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.StateView.stateName next ++ "]~" ++ modeSpell μ

end Tile.Construction.Passes.Delay.NorthSpelling


