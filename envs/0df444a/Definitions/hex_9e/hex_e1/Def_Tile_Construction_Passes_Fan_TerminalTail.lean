-- Prove2me | Definitions.hex_9e.hex_e1.Def_Tile_Construction_Passes_Fan_TerminalTail
-- name    : Tile_Construction_Passes_Fan_TerminalTail
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:21:24.490807+00:00
-- url     : https://prove2.me/theorems/9ee1b229-5f7f-42ff-ad0c-db62748049bf
-- title:
--   Tile.Construction.Passes.Fan.TerminalTail
-- statement:
--   The terminal suffix fibre in the canonical FAN-local union.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.TerminalTail` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/TerminalTail.lean

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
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
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalTailReceivers

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Current source tile for each remaining terminal edge. -/
def currentMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  if k = 0 then Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove p s b
  else nextMove p s b (k - 1)

/-- Earlier terminal predecessor needed as the non-output blocker. -/
def backMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  if k = 0 then Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove p s b
  else if k = 1 then Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove p s b
  else nextMove p s b (k - 2)

/-- Remaining odd horizontal edges precede the final vertical drop. -/
def out (p : Parity) (k : Nat) : Direction 3 :=
  if p && decide (k < 2) then xp else zm

/-- Third rows receive west; subsequent even rows receive above. -/
def back (p : Parity) (k : Nat) : Direction 3 :=
  if p || decide (k = 0) then xm else zp

end Tile.Construction.Passes.Fan.TerminalTail


