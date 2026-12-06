-- Prove2me | Definitions.hex_5f.hex_c0.Def_Tile_ATAM_PassService
-- name    : Tile_ATAM_PassService
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:40:10.07717+00:00
-- url     : https://prove2.me/theorems/5fc0c0c7-2c6e-4483-afb9-85b6b5dae47c
-- title:
--   Tile.ATAM.PassService
-- statement:
--   Pass services and the product world of local controllers (the source analysis §2–§4, §6.2).
--
--   Definition layer of module `Tile.ATAM.PassService` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/PassService.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_6d.hex_af.Def_Tile_ATAM_PassProgram
import Definitions.hex_ad.hex_35.Def_Tile_ATAM_SpatialBlock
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.ATAM.R5Service

open Tile.ATAM Tile.Geometry

open Tile.Construction.Probe.CrossBlock

variable {Label : Type} [DecidableEq Label]

/-- Simulator cells. -/
abbrev Cell := Position 3

/-- Target macroblock indices. -/
abbrev Macro := Position 2

/-- The four sides of a macroblock. -/
abbrev Side := Fin 4

/-- A directed macroblock edge: source block and outgoing side. -/
abbrev Edge := Macro × Side

/-- Simulator tile types. -/
abbrev Tile3 (Label : Type) := TileType 3 (GluePort Label)

/-- **A cursor** of a pass program: the current control node, the accumulated
ledger at that node, and the phase of the node's pass. -/
structure Cursor {U : System 3 Label} (P : PassProgram U) where
  /-- Current control node. -/
  control : P.Control
  /-- Accumulated ledger at that node. -/
  ledger : Ledger 3
  /-- Phase of the running pass. -/
  phase : (P.pass control).Phase

/-- **The service contract of a declared pass.**  `frontier q` is the exact
set of enabled moves inside `A.mayWrite` at an active phase `q`; `reserve` is
the protected future material; `owesMove` is a structural work obligation
(not true for every waiting phase) that forces a nonempty frontier;
`completion` is demand-specific: from any active phase, every *feasible*
outcome is reached by an explicit placement run inside the footprint. -/
structure PassService {U : System 3 Label}
    (A : DeclaredPass U) where
  /-- Advertised moves of each phase. -/
  frontier : A.Phase → Finset (Cell × Tile3 Label)
  /-- Every advertised move lies in the checked scope `mayWrite`. -/
  frontier_inside : ∀ q m, m ∈ frontier q → m.1 ∈ A.mayWrite
  /-- Inside `mayWrite`, the enabled moves of an active phase are exactly the
  advertised ones. -/
  frontier_exact : ∀ q st,
    A.done q = none → U.Producible st → A.At q st →
    ∀ p ∈ A.mayWrite, ∀ t,
      U.CanAttach st p t ↔ (p, t) ∈ frontier q
  /-- Protected future cells. -/
  reserve : Set Cell
  /-- Reserve cells are guarded by the pass. -/
  reserve_guarded : ∀ p ∈ reserve, p ∈ A.guard
  /-- Structural work obligation; not true for every waiting phase. -/
  owesMove : A.Phase → Prop
  /-- A phase that owes a move advertises one. -/
  owesMove_nonempty : ∀ q, owesMove q → (frontier q).Nonempty
  /-- Must mean an independently specified permitted outcome,
  e.g. the desired eligible SELECT entry, not "a run exists". -/
  feasible : A.Phase → A.Outcome → Prop
  /-- Demand-specific completion by an explicit run inside the footprint. -/
  completion : ∀ q st o,
    A.done q = none → U.Producible st → A.At q st → feasible q o →
    ∃ (l : List U.Placement) (fin : U.State) (q' : A.Phase),
      U.PlacementRun st l fin ∧
      (∀ m ∈ l, m.position ∈ A.mayWrite) ∧
      A.At q' fin ∧ A.done q' = some o

/-- **A family of strands** for one slot: a program per argument, its
soundness, a service contract per control node, the post-commit controls, the
argument backing, the waiting predicate, and the persistent retirement
receipts (monotone; produced from every ready leaf). -/
structure Family (U : System 3 Label) where
  /-- Arguments (word, side, choice, ...). -/
  Args : Type
  /-- The program run on each argument. -/
  program : Args → PassProgram U
  /-- Its composition obligations. -/
  sound : ∀ a, (program a).Sound
  /-- The service contract of every control node. -/
  service : (a : Args) → (c : (program a).Control) →
    PassService ((program a).pass c)
  /-- Post-commit controls (publication requires commitment). -/
  post : (a : Args) → (program a).Control → Prop
  /-- Physical backing of the arguments. -/
  argsBacked : Args → U.State → Prop
  /-- The waiting predicate. -/
  idle : U.State → Prop
  /-- Persistent receipt of a retired strand. -/
  finished : (a : Args) → (program a).Result → U.State → Prop
  /-- Receipts persist under growth. -/
  finished_mono : ∀ a r {x y : U.State},
    Configuration.IsSubconfiguration x.1 y.1 →
    finished a r x → finished a r y
  /-- A ready leaf produces the receipt. -/
  retire : ∀ a r st, U.Producible st →
    (program a).Ready r st → finished a r st

/-- The three modes of a job. -/
inductive JobMode {U : System 3 Label} (F : Family U) where
  | waiting
  | running (a : F.Args) (cursor : Cursor (F.program a))
  | retired (a : F.Args) (result : (F.program a).Result)

/-- Service slots of one macroblock. -/
inductive Slot (auxCount : ℕ) where
  | intake (side : Side)
  | centre
  | selected
  | dispatch
  | outgoing (chain : Fin 3)
  | aux (kind : Fin auxCount)
  deriving DecidableEq

/-- The observed record of one macroblock. -/
structure BlockRecord (Payload TargetTile : Type) where
  /-- Seed block. -/
  seed : Bool
  /-- Authenticated input per side. -/
  input : Side → Option Payload
  /-- Race winner. -/
  winner : Option Side
  /-- SELECT decision (winning side, table entry). -/
  decision : Option (Side × ℕ)
  /-- Decoded target tile. -/
  decoded : Option TargetTile

/-- Static spatial regions of the service invariant. -/
inductive SpatialOwner where
  /-- An ordinary macroblock region. -/
  | block (b : Macro)
  /-- The handoff interface of a delivery edge. -/
  | handoff (e : Edge)
  deriving DecidableEq

/-- The region family of macroblock blocks and handoff blocks. -/
def regionOf (blk : Macro → Block 3 Label) (hand : Edge → Block 3 Label) :
    SpatialOwner → Block 3 Label
  | .block b => blk b
  | .handoff e => hand e

/-- **Construction data** of a concrete machine: its logical blocks, one
family per slot, and the physical meaning of claims, inputs, SELECT
evidence and publications.  None of these predicates asserts a simulation
conclusion. -/
structure Model (U : System 3 Label) (TargetTile : Type) where
  /-- Number of auxiliary slots. -/
  auxCount : ℕ
  /-- Delivered words. -/
  Payload : Type
  /-- Ordinary macroblock regions (handoff cells removed from `own`). -/
  blk : Macro → Block 3 Label
  /-- Static handoff-interface regions, one per delivery edge. -/
  handoffBlk : Edge → Block 3 Label
  /-- Compatibility of the full static partition. -/
  compatible : Compatible (regionOf blk handoffBlk)
  /-- One strand family per slot. -/
  family : (b : Macro) → Slot auxCount → Family U
  /-- A job in a given mode may act on a handoff cell of an edge (the relation
  may read the job's arguments, hence the delivered word). -/
  handoffActor : (b : Macro) → (s : Slot auxCount) → JobMode (family b s) → Cell → Edge → Prop
  /-- Every declared handoff action lands in that edge's interface. -/
  handoffActor_mem : ∀ b s (j : JobMode (family b s)) p e,
    handoffActor b s j p e → p ∈ (handoffBlk e).own
  /-- Centre (claim) cell. -/
  centre : Macro → Cell
  /-- Claim tile of each side. -/
  claimTile : Macro → Side → Tile3 Label
  /-- Seed blocks. -/
  seedBlock : Macro → Prop
  /-- Enumerated seed inputs. -/
  seedInput : Macro → Side → Payload → Prop
  /-- Complete keyed input receipt. -/
  inputAt : Macro → Side → Payload → U.State → Prop
  /-- Physical SELECT take/readout evidence. -/
  selectEvidence : Macro → Side → Payload → ℕ → TargetTile →
    U.State → Prop
  /-- Destination block of an edge. -/
  destination : Edge → Macro
  /-- Receiving side of an edge. -/
  receivingSide : Edge → Side
  /-- Delivery corridor cells of an edge. -/
  deliveryCells : Edge → Finset Cell
  /-- Complete keyed publication receipt. -/
  publishedAt : Edge → Payload → U.State → Prop
  /-- Syntactic product-state grammar, including sleeping/loser jobs,
  winner-only activation, SELECT outcomes and spawn/join wiring. -/
  protocol : (b : Macro) → BlockRecord Payload TargetTile →
    ((s : Slot auxCount) → JobMode (family b s)) → Prop

namespace Model

variable {U : System 3 Label} {TargetTile : Type}

end Model

namespace PassService

variable {U : System 3 Label} {A : DeclaredPass U} (Sv : PassService A)

end PassService

section Dispatch

variable {U : System 3 Label} {TargetTile : Type}

end Dispatch

section Attach

variable {U : System 3 Label} {TL : Type} [DecidableEq TL] {scale : ℕ+}

end Attach

end Tile.ATAM.R5Service


