-- Prove2me | Definitions.hex_2d.hex_d4.Def_Tile_Construction_Select_Reach
-- name    : Tile_Construction_Select_Reach
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:29:30.79884+00:00
-- url     : https://prove2.me/theorems/2dd4375f-d28d-4ca5-b807-112e599dfcc7
-- title:
--   Tile.Construction.Select.Reach
-- statement:
--   Code tables as reachable sets.
--
--   Definition layer of module `Tile.Construction.Select.Reach` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Reach.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_82.hex_f8.Def_Tile_Construction_Select_Fast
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

/-- The fuel of the list merges: more steps than any merge takes (the lists have at most a few
thousand pairs). A constant, so no `length` is evaluated. -/
def listFuel : ℕ := 65536

/-- The pairs of the sorted list `xs` whose code does not occur in the sorted list `ys` (`fuel`
bounds the total length). -/
def newByCode : ℕ → List (σ × ℕ) → List (σ × ℕ) → List (σ × ℕ)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if code x.1 < code y.1 then x :: newByCode f xs (y :: ys)
      else if code x.1 = code y.1 then newByCode f xs ys
      else newByCode f (x :: xs) ys

/-- Merge two lists sorted by code (`fuel` bounds the total length). -/
def mergeByCode : ℕ → List (σ × ℕ) → List (σ × ℕ) → List (σ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if code x.1 ≤ code y.1 then x :: mergeByCode f xs (y :: ys)
      else y :: mergeByCode f (x :: xs) ys

/-- Merge two lists sorted by code, one pair per code; on equal codes the pair of the left list
stays (it was listed first) (`fuel` bounds the total length). -/
def unionByCode : ℕ → List (σ × ℕ) → List (σ × ℕ) → List (σ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if code x.1 < code y.1 then x :: unionByCode f xs (y :: ys)
      else if code x.1 = code y.1 then x :: unionByCode f xs ys
      else y :: unionByCode f (x :: xs) ys

/-- One pass of the bottom-up merge sort: neighbouring runs merged. -/
def unionPass : List (List (σ × ℕ)) → List (List (σ × ℕ))
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => unionByCode code listFuel xs ys :: unionPass rest

/-- Passes until one run is left (`fuel` bounds the passes). -/
def unionRuns : ℕ → List (List (σ × ℕ)) → List (σ × ℕ)
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | n + 1, xs :: ys :: rest => unionRuns n (unionPass code (xs :: ys :: rest))

/-- **Sort by code, one pair per code, the first listed pair of each code staying**: a bottom-up
merge sort (`unionRuns` from singleton runs; `32` passes sort `2 ^ 32` pairs). The result is a
balanced tree of `unionByCode` of depth `⌈log₂ m⌉` over the `m` pairs, so forcing any cell nests
`O(log m)` merges. It is the list `foldl (insertByCode code) []` built, without the `m`-deep chain
of inserts that fold leaves. -/
def sortByCode (l : List (σ × ℕ)) : List (σ × ℕ) :=
  unionRuns code 32 (l.map fun x => [x])

/-- **Forces a layer**: every cell, every code and every table state of the list (always `true`,
`ready_eq_true`). `List.all` puts the recursive call in tail position of `&&`, so the walk itself
does not nest (as the 5808-row `data_opts` walk of the certificates). -/
def ready (l : List (σ × ℕ)) : Bool :=
  l.all fun x => Nat.ble 0 (code x.1 + x.2)

/-- **The reachable pairs**, layer by layer: `seen` (sorted by code) and the last layer `frontier`;
the next layer is the successors of the frontier not seen yet, sorted by code with the first pair of
each code. Stops when a layer is empty or the fuel is spent. The layer is forced (`ready`) before
the next one is computed.

`@[irreducible]`: only the kernel evaluates the search (inside `decide +kernel`). The elaborator
never unfolds it, so a unification between two names of the same computed table (`BF1e.alignCode`
and `BFTable.bf0e.alignCode`, both `BF.alignCode`) cannot fall into evaluating the search; the
lemmas about it use its equations (`reachCodes_sound`). -/
@[irreducible] def reachCodes (succ : σ × ℕ → List (σ × ℕ)) : ℕ → List (σ × ℕ) → List (σ × ℕ) →
    List (σ × ℕ)
  | 0, seen, _ => seen
  | f + 1, seen, frontier =>
      let new := newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen
      if new.isEmpty then seen
      else
        let seen' := mergeByCode code listFuel seen new
        if ready code new && ready code seen' then reachCodes succ f seen' new else seen'

end Reach

/-- The fuel of the code tables: more layers than any BF scan needs (at most `48`). -/
def reachFuel : ℕ := 64

section Scans

variable {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool) (alpha : List Sym) (t : T Rec)

/-- The successors of a pair under a wrapped scan: every admissible symbol of the alphabet, with the
table state after reading its encoding. -/
def scanSucc (x : σ × ℕ) : List (σ × ℕ) :=
  alpha.filterMap fun s =>
    if adm x.1 s then some ((step x.1 s).2, (tableScanT t x.2 (symBitsF s)).1) else none

/-- **The code table of a wrapped scan**: the pairs reachable from `(q0, table state after the
header bit)`. -/
def scanReach (D : Data) (K : KeyCode σ) (start : ℕ) (q0 : σ) : List (σ × ℕ) :=
  reachCodes K.code (scanSucc step adm alpha (recTree D)) reachFuel
    [(q0, (D.pick start true false).2)] [(q0, (D.pick start true false).2)]

end Scans

/-- The successors of a SELECT pair: every symbol the grammar accepts, under either act `selectStep`
accepts, with the table state after reading its encoding under that act. -/
def selSucc (alpha : List Sym) (t : T Rec) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) :
    List ((Ph × (Bool × Bool × Bool × Bool)) × ℕ) :=
  alpha.flatMap fun s => [Act.skip, Act.take].filterMap fun a =>
    if phStep x.1.1 s = phBad then none
    else (selectStep (fun _ => a) (canon x.1.2) s).map fun r =>
      ((phStep x.1.1 s, sig r.2), (tableScanT t x.2 ((encF s).map fun b => (b, isTake a))).1)

/-- **The SELECT code table**: the pairs reachable from `((ph0, no signature), table state after the
header bit)`. -/
def selReach (alpha : List Sym) (D : Data) (K : KeyCode (Ph × (Bool × Bool × Bool × Bool)))
    (start : ℕ) :
    List ((Ph × (Bool × Bool × Bool × Bool)) × ℕ) :=
  reachCodes K.code (selSucc alpha (recTree D)) reachFuel
    [((ph0, (false, false, false, false)), (D.pick start true false).2)]
    [((ph0, (false, false, false, false)), (D.pick start true false).2)]

end Tile.Construction.Select.Select


