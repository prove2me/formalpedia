-- Prove2me | Definitions.hex_98.hex_76.Def_Tile_Construction_Select_OutTable
-- name    : Tile_Construction_Select_OutTable
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:05:16.643954+00:00
-- url     : https://prove2.me/theorems/987610bb-1f99-4eae-a248-ed941a647017
-- title:
--   Tile.Construction.Select.OutTable
-- statement:
--   The physical OUT pass on any certified BF table (P11/I2).
--
--   Definition layer of module `Tile.Construction.Select.OutTable` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OutTable.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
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

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

deriving instance DecidableEq for Tile.Construction.Passes.Out.CarriedWord.OState

/-- `seg` clamped at `4`. -/
def normO (q : OState) : OState := ⟨q.dig, q.insel, min q.seg 4, q.tgt, q.ok⟩

/-- Digit symbols. -/
def isD : Sym → Bool
  | Sym.D _ => true
  | _ => false

/-- **The finite OUT scan**: `outStep d` with a digit count and `seg` clamped
at `4`; `E` changes nothing. -/
def outStepN (d : Fin 4) (g : ℕ × OState) : Sym → Sym × (ℕ × OState)
  | Sym.E => (Sym.E, g)
  | s => ((outStep d g.2 s).1, (g.1 + (if isD s then 1 else 0), normO (outStep d g.2 s).2))

/-- A third digit is not admissible (`b2.py` `out`: `len(dbits) >= 2` is bad). -/
def outAdm (g : ℕ × OState) : Sym → Bool
  | Sym.D _ => decide (g.1 < 2)
  | _ => true

/-- The OUT key of the finite scan. -/
def outKeyN (g : ℕ × OState) : Key := outKey g.2

/-- The initial OUT state. -/
def oq0 : OState := ⟨0, false, 0, false, false⟩

/-- The initial state of the finite scan. -/
def oq0N : ℕ × OState := (0, oq0)

/-- The symbols an OUT pass reads: digits, all four headers, segment headers,
flags, and the auxiliary symbols. -/
def outAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B false true, Sym.B true false,
    Sym.B true true, Sym.SEG false, Sym.SEG true] ++ flagAlphabet ++ auxAlphabet

/-- **The OUT code table** of a table for winner side `d` (`Tile.Construction.Select.Reach`): the
pairs reachable from `(ph0, oq0N)` under the wrapped finite OUT scan, in the tuple form `outCodeOf`
reads. -/
def outReachCode (D : Data) (d : Fin 4) (start : ℕ) :
    List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ) :=
  (scanReach (gstep (outStepN d)) (admG outAdm) outAlphabet D outKeyCode start (ph0, oq0N)).map
    fun x => (x.1.1, (x.1.2.1, x.1.2.2.dig, x.1.2.2.insel, x.1.2.2.seg, x.1.2.2.tgt, x.1.2.2.ok),
                x.2)

/-- The receiver of an OUT key: `LIFT` is the physical `bterm` (LIFT_1) key;
`HALT` has none. -/
def kidOut (b : ℕ) : Key → Option ℕ
  | Key.LIFT => some b
  | _ => none

/-- The generated OUT code list with `ℕ × OState` keys. -/
def outCodeOf (l : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ)) :
    List ((Ph × (ℕ × OState)) × ℕ) :=
  l.map fun x => ((x.1, (x.2.1.1, ⟨x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2.1,
    x.2.1.2.2.2.2.2⟩)), x.2.2)

/-- **A certified OUT table**: a certified BF table with a winner side, an OUT
start state and a live `bterm` key, whose OUT code table passes the symbol,
end and header checks for the finite OUT scan of that side. -/
structure BFOutTable where
  /-- the certified BF table (its data carries the OUT rows) -/
  base : BFTable
  /-- the winner side of the table -/
  side : Fin 4
  outStart : ℕ
  keyBterm : ℕ
  outCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ)
  out_scan : base.data.scanCheckB (gstep (outStepN side)) (admG outAdm) outAlphabet
    (outCodeOf outCode) = true
  out_end : base.data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true
  out_header : base.data.headerScanCheckB (outCodeOf outCode) outStart (ph0, oq0N) = true
  out_start : outStart < base.data.n
  live : keyBterm ∈ base.data.liveKeys

namespace BFOutTable

variable (T : BFOutTable)

/-- The OUT start state. -/
def outS : Fin T.base.data.n := ⟨T.outStart, T.out_start⟩

end BFOutTable

end Tile.Construction.Select.Select


