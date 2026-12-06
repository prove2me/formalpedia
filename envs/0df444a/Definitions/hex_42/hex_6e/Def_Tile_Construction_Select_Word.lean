-- Prove2me | Definitions.hex_42.hex_6e.Def_Tile_Construction_Select_Word
-- name    : Tile_Construction_Select_Word
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:06:06.766518+00:00
-- url     : https://prove2.me/theorems/426e3a61-a9ec-47aa-a254-e418eb606584
-- title:
--   Tile.Construction.Select.Word
-- statement:
--   The physical SELECT pass computes `Tile.Construction.Passes.Out.CarriedWord.selectPass`.
--
--   Definition layer of module `Tile.Construction.Select.Word` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Word.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4b.hex_ad.Def_Tile_Construction_Passes_Out_CarriedWord
import Definitions.hex_db.hex_62.Def_Tile_Construction_Select_Select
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

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The six-bit encoding of `b2.py` (lines 23-29): `p0` structural, `p1p2p3`
kind or flag bits, `p4` mark, `p5` the time-shared `B†`.  Symbols outside the
bit machine's alphabet (`cnt`, `S`, `P`) have no encoding (empty). -/
def enc : Sym → List Bool
  | Sym.D x => [false, true, false, true, x, false]
  | Sym.B star dag => [false, false, true, true, star, dag]
  | Sym.SEG l => [false, true, false, false, l, false]
  | Sym.flag m em t => [true, decide (m ≠ Mark.n), decide (m = Mark.f), em, t, false]
  | Sym.E => [false, false, true, false, false, false]
  | _ => []

/-- The same alphabet as a list. -/
def alphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.SEG false, Sym.SEG true,
    Sym.flag Mark.n false false, Sym.flag Mark.y false false, Sym.flag Mark.f false false]

/-- The choice act of a symbol's bits. -/
def isTake : Act → Bool
  | Act.take => true
  | Act.skip => false

/-- What the bit machine remembers of a SELECT state: `B0` seen, in the LIVE
segment, the next flag is the segment's first, something taken. -/
def sig (q : SState) : Bool × Bool × Bool × Bool := (q.b0, q.live, q.first, q.taken.isSome)

/-- A representative SELECT state of a signature (ordinal `0`). -/
def canon (g : Bool × Bool × Bool × Bool) : SState :=
  ⟨g.1, g.2.1, g.2.2.1, 0, if g.2.2.2 then some 0 else none⟩

namespace Data

variable (D : Data)

/-- The table run with the written bits. -/
def tableScan : ℕ → List (Bool × Bool) → ℕ × List Bool
  | s, [] => (s, [])
  | s, σ :: w => ((tableScan (D.pick s σ.1 σ.2).2 w).1,
      (D.pick s σ.1 σ.2).1 :: (tableScan (D.pick s σ.1 σ.2).2 w).2)

theorem tableScan_fst : ∀ (s : ℕ) (w : List (Bool × Bool)), (D.tableScan s w).1 = tableRun D s w
  | _, [] => rfl
  | s, σ :: w => tableScan_fst (D.pick s σ.1 σ.2).2 w

theorem tableScan_append : ∀ (s : ℕ) (l1 l2 : List (Bool × Bool)),
    D.tableScan s (l1 ++ l2) =
      ((D.tableScan (D.tableScan s l1).1 l2).1, (D.tableScan s l1).2 ++
          (D.tableScan (D.tableScan s l1).1 l2).2)
  | _, [], _ => rfl
  | s, σ :: l1, l2 => by
      simp only [List.cons_append, tableScan]
      rw [tableScan_append]

end Data

namespace Data

variable {D : Data}

/-- The initial SELECT state. -/
def q0 : SState := ⟨false, false, false, 0, none⟩

end Data

end Tile.Construction.Select.Select


