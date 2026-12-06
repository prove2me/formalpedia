-- Prove2me | Definitions.hex_39.hex_4c.Def_Tile_Construction_Passes_Delay_Spelling
-- name    : Tile_Construction_Passes_Delay_Spelling
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:07:48.6503+00:00
-- url     : https://prove2.me/theorems/394c8c6b-f499-40b6-8d69-ef71a869b8b2
-- title:
--   Tile.Construction.Passes.Delay.Spelling
-- statement:
--   Exact source spelling on the operational DELAY label image.  The reset.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.Spelling` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Spelling.lean

import Definitions.hex_3d.hex_00.Def_Tile_Construction_Passes_Delay_NorthSpelling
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

namespace Tile.Construction.Passes.Delay.Spelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling

def routePortSpell (p : Parity) : RoutePort → String
  | .tailEdge i => "c43-r1-edge[tail," ++ paritySpell p ++ "," ++
      toString i ++ "]"
  | .tailFork => "c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]"
  | .lowerStart first => "c43-r1-reset-lower[" ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "]"
  | .upperStart => "c43-r1-reset-upper[" ++ paritySpell p ++ "]"
  | .lowerEdge first i => "c43-r1-edge[lower," ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "," ++
      toString i ++ "]"
  | .headEdge i => "c43-r1-edge[head," ++ paritySpell p ++ "," ++
      toString i ++ "]"
  | .excursionEdge i => "c43-r1-edge[dlyx," ++ paritySpell p ++
      "," ++ toString i ++ "]"

def routeSpell (μ : Mode) (p : Parity) (k : DKey)
    (port : RoutePort) : String :=
  routePortSpell p port ++ "#" ++ keySpell k ++ "~" ++ modeSpell μ

/-- Designed UNIFORM turn gate: the selected TRAVEL launch parity in frame one.
This source change requires a separate frozen-stock census and repin. -/
def gateSpell (μ : Mode) (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++
    ":kTRV.H" ++ modeSpell μ ++
    ",3]]]@F1"

def spell : Tile.Construction.Passes.Delay.Core.Label → String
  | .north μ port => Tile.Construction.Passes.Delay.NorthSpelling.spell μ port
  | .guide μ p next port =>
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p next port
  | .excursion _ _ _ _ => "UNUSED-EXCURSION-LABEL"
  | .resetStart μ p token =>
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p token
  | .west g => Tile.Construction.Passes.Delay.WestSpelling.spell g
  | .route μ p k port => routeSpell μ p k port
  | .gate μ p => gateSpell μ p

end Tile.Construction.Passes.Delay.Spelling


