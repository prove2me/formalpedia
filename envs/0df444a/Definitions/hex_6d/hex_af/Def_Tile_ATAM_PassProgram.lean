-- Prove2me | Definitions.hex_6d.hex_af.Def_Tile_ATAM_PassProgram
-- name    : Tile_ATAM_PassProgram
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:36:18.549282+00:00
-- url     : https://prove2.me/theorems/6daf93a2-a780-4135-a502-439c8a63fbcb
-- title:
--   Tile.ATAM.PassProgram
-- statement:
--   Pass programs: dependent sequencing with a residue ledger.
--
--   Definition layer of module `Tile.ATAM.PassProgram` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/PassProgram.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_38.hex_e4.Def_Tile_ATAM_DeclaredPass
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile

namespace ATAM

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A pass program**: a control graph whose nodes carry declared passes and
whose edges are chosen by pass outcomes. -/
structure PassProgram (S : System d Label) where
  /-- Control nodes (they may carry semantic data: a winner, a selection). -/
  Control : Type
  /-- Final results (the block's outgoing handoffs). -/
  Result : Type
  /-- The pass at each node. -/
  pass : Control → DeclaredPass S
  /-- The first node. -/
  first : Control
  /-- The ledger at the first entry: incoming seed/blockers occupied, the block
  reserve vacant. -/
  init : Ledger d
  /-- The dependent bind: where a completed pass with outcome `o` goes. -/
  next : (c : Control) → (pass c).Outcome → Control ⊕ Result
  /-- Remaining work. -/
  rank : Control → ℕ
  /-- Every internal seam decreases the remaining work. -/
  rank_next : ∀ c o c', next c o = Sum.inl c' → rank c' < rank c

namespace PassProgram

variable {S : System d Label} (P : PassProgram S)

/-- **Reachable control with its accumulated ledger.** -/
inductive Reach : P.Control → Ledger d → Prop
  | first : Reach P.first P.init
  | step {c : P.Control} {L : Ledger d} (o : (P.pass c).Outcome) {c' : P.Control} :
      Reach c L → P.next c o = Sum.inl c' →
        Reach c' (L.advance ((P.pass c).effect o))

/-- **The obligations of a program** (see the module docstring). -/
structure Sound : Prop where
  /-- The ledger gate at every reachable entry. -/
  covers : ∀ c L, P.Reach c L → L.Covers (P.pass c).entry.need
  /-- Known-vacant cells outside the running pass are guarded by it. -/
  guard : ∀ c L, P.Reach c L → ∀ p ∈ L.vacant, p ∉ (P.pass c).mayWrite →
    p ∈ (P.pass c).guard
  /-- The seam: exit frontier claim and extra give the next entry's. -/
  port : ∀ c o c', P.next c o = Sum.inl c' → ∀ st, S.Producible st →
    ((P.pass c).exit o).frontier.Holds st → ((P.pass c).exit o).extra st →
      (P.pass c').entry.frontier.Holds st ∧ (P.pass c').entry.extra st

/-- **In pass `c` at phase `q`** with ledger `L`: `c` is reached with `L`, the
pass classifier holds, and the ledger frame holds outside the pass's writes. -/
def InPass (c : P.Control) (L : Ledger d) (q : (P.pass c).Phase) (st : S.State) : Prop :=
  P.Reach c L ∧ (P.pass c).At q st ∧ L.Frame (P.pass c).mayWrite st.1

/-- **Ready at result `r`**: some reachable pass has completed at `st` with an
outcome that `next` sends to `r`. -/
def Ready (r : P.Result) (st : S.State) : Prop :=
  ∃ c L q o, P.InPass c L q st ∧ (P.pass c).done q = some o ∧ P.next c o = Sum.inr r

end PassProgram

end ATAM

end Tile


