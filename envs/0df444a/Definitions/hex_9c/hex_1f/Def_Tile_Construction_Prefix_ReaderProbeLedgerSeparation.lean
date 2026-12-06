-- Prove2me | Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
-- name    : Tile_Construction_Prefix_ReaderProbeLedgerSeparation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:32:34.822934+00:00
-- url     : https://prove2.me/theorems/9c1fc5b2-e3ed-4e41-baa9-9759dfbd9264
-- title:
--   Tile.Construction.Prefix.ReaderProbeLedgerSeparation
-- statement:
--   Finite geometry for the PROBE row/reset history.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderProbeLedgerSeparation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderProbeLedgerSeparation.lean

/- GENERATED PROBE LEDGER SEPARATION. DO NOT EDIT BY HAND. -/

import Definitions.hex_0a.hex_1c.Def_Tile_Construction_Probe_ResetData
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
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

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Construction.Prefix.Q6serGen

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

/-- Reset geometry classes: tail, first column, middle column, head, exit.
Only classes `0..3` are writes; class `4` is the unplaced reset handoff.
The natural-number index lets the same list serve both finite domains. -/
def resetClassCells (p : Parity) : ℕ → List Cell
  | 0 => (resetTail p).map Entry.cell
  | 1 => (colT p true).map Entry.cell
  | 2 => (colT p false).map Entry.cell
  | 3 => (resetHead p).map Entry.cell
  | 4 => [(nextLu p).cell]
  | _ => []

/-- Permitted target-column offsets for a probe station followed by a reset.
The tail is east of every station; the head and exit are west of every station. -/
def probeResetColumns (k : ℕ) (d : ℤ) : Bool :=
  if k = 0 then decide (0 ≤ d)
  else if k = 3 ∨ k = 4 then decide (d ≤ 0)
  else true

/-- The only restrictions needed between successive resets: a middle column
cannot share the tail's column, and no column can lie west of the head. -/
def resetResetColumns (k k' : ℕ) (d : ℤ) : Bool :=
  if k = 2 ∧ k' = 0 then decide (d ≠ 0)
  else if k = 3 ∧ (k' = 1 ∨ k' = 2) then decide (0 ≤ d)
  else true

/-- The common y interval for all row/reset writes and required-vacant cells. -/
def yBounds (c : Cell) : Bool := decide ((-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25)

end Tile.Construction.Prefix.ReaderProbeLedgerSeparation


