-- Prove2me | Definitions.hex_5e.hex_fe.Def_Tile_Construction_Passes_Delay_WestSpelling
-- name    : Tile_Construction_Passes_Delay_WestSpelling
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:51:41.51212+00:00
-- url     : https://prove2.me/theorems/5efee96a-3691-474e-a6be-a0d1f0c983df
-- title:
--   Tile.Construction.Passes.Delay.WestSpelling
-- statement:
--   Source serialization for the keyed DELAY west-chain glue.  The semantic.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.WestSpelling` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/WestSpelling.lean

import Definitions.hex_1c.hex_27.Def_Tile_Construction_Passes_Lift_Lft1Store_grp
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

namespace Tile.Construction.Passes.Delay.WestSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

def modeSpell : Mode → String
  | .D => "D"
  | .T => "T"

def paritySpell : Parity → String
  | .even => "e"
  | .odd => "o"

def bitSpell (b : Bool) : String := if b then "1" else "0"

def keySpell : DKey → String
  | .idle phase => "DLYi" ++ toString phase
  | .deposit phase bit first final =>
      "DLYd" ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else "")
  | .dormant => "DLYdormant"

def portSpell (p : Parity) : WestPort → String
  | .entrance => "c43-r1-reset-west-in[" ++ paritySpell p ++ "]"
  | .edge i => "c43-r1-edge[west," ++ paritySpell p ++ "," ++
      toString i.val ++ "]"
  | .arrive => "c43-r1-reset-arrive[" ++ paritySpell p ++ "]"

def spell (g : WestLabel) : String :=
  portSpell g.parity g.port ++ "#" ++ keySpell g.key ++ "~" ++ modeSpell g.mode

end Tile.Construction.Passes.Delay.WestSpelling


