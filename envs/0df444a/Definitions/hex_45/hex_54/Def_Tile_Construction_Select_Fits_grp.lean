-- Prove2me | Definitions.hex_45.hex_54.Def_Tile_Construction_Select_Fits_grp
-- name    : Tile_Construction_Select_Fits_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:08:38.455391+00:00
-- url     : https://prove2.me/theorems/45548fed-65b4-404a-a2f8-bb9c20f00012
-- title:
--   Select.Fits and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Select.CarriedWordSelection`, `Tile.Construction.Select.Scan`, `Tile.Construction.Select.SiteIndex`, `Tile.Construction.Select.Fits`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/CarriedWordSelection.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Scan.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/SiteIndex.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Fits.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_42.hex_6e.Def_Tile_Construction_Select_Word
import Definitions.hex_5f.hex_19.Def_Tile_Construction_Encoding_TileSetEncoder
import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result

-- source: Tile.Construction.Select.CarriedWordSelection
section

set_option autoImplicit false

namespace Tile.Construction.Select.CarriedWordSelection

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet markAt Binds)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Encoding.TileSetEncoder (Side4)

open Tile.Construction.Passes.Out.CarriedWord

/-- Segment index to Figure-13 compass side: N, E, S, W. -/
def side4 (s : Fin 4) : Side4 :=
  match s with
  | ⟨0, _⟩ => Side4.N
  | ⟨1, _⟩ => Side4.E
  | ⟨2, _⟩ => Side4.S
  | _ => Side4.W

/-- **The direction a segment's tiles bind across.**  Segment `s` of a record lists the
tiles placed one `s`-step from the record's tile (`b2.py` `rho`: flag `j` is `y` iff face
`s` of the record's tile meets face `opp s` of tile `j`), which is ROUND3's `ρ_d(k)`: OUT
writes `LIVE` on the absolute exit side.  Such a child reaches its parent one
`(side4 (s + 2)).dir`-step away, the `Tile.Construction.Encoding.SideEncoder.Binds` orientation. -/
def segDir (s : Fin 4) : Direction 2 := (side4 (s + 2)).dir

/-- `s + 2` is the opposite compass side. -/
@[simp] theorem side4_add_two (s : Fin 4) : side4 (s + 2) = (side4 s).opp := by
  fin_cases s <;> rfl

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The flag table of the carried word built from a target code: record `r`
(`1 ≤ r ≤ |T|`) is tile `r - 1`; its segment `s` is the mark column of the
Figure-13 side string `Tile.Construction.Encoding.TileSetEncoder.sideOf (r - 1) (side4 (s + 2))`,
the tiles placed one `s`-step from tile `r - 1` (`segDir`). -/
def codeTab (r : ℕ) (s : Fin 4) : List Mark :=
  if h : 1 ≤ r ∧ r - 1 < code.tiles.length then
    (Tile.Construction.Encoding.TileSetEncoder.sideOf code hcode ⟨r - 1, h.2⟩ (side4 (s + 2))).map
        Prod.fst
  else []

/-- The carried word's content for a target code (the counters, digits and
probe bits are free). -/
def codeContent (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    Content :=
  ⟨code.tiles.length, dig, cb, codeTab code hcode, probe⟩

/-- The tile whose record is `r`. -/
def recTile (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) : TargetTile code :=
  tileAt code ⟨r - 1, by omega⟩

/-- A segment of a real record is the `Tile.Construction.Encoding.SideEncoder` mark column of that
tile's side. -/
theorem codeTab_eq (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4) :
    codeTab code hcode r s =
      List.ofFn (markAt code hcode (recTile code r h) (segDir s)) := by
  unfold codeTab
  rw [dif_pos ⟨h.1, by omega⟩, Tile.Construction.Encoding.TileSetEncoder.sideOf_eq_sideString]
  simp [Tile.Construction.Encoding.SideEncoder.sideString, List.map_ofFn, Function.comp_def,
      recTile, segDir]

/-- The code's carried word is well formed: every segment lists all `|T|`
tiles. -/
theorem codeContent_wf (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    (codeContent code hcode dig cb probe).WF := by
  intro r s h1 h2
  simp only [codeContent] at h2 ⊢
  rw [codeTab_eq code hcode r ⟨h1, h2⟩ s, List.length_ofFn]

end Tile.Construction.Select.CarriedWordSelection



end

-- source: Tile.Construction.Select.Scan
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- **The physical encoding of one word symbol** (R5 §1.1a): a counter pair
`cnt b a` is `BIT b · BIT a`, a separator is `S(m)`, a probe bit is `BIT x`
(`trv.py` `BIT(v) = 0000v0`, `S(m) = 0001m0`); the record symbols and `E` keep
their `b2.py` six-bit words `enc`. -/
def encF : Sym → List Bool
  | Sym.cnt b a => [false, false, false, false, b, false, false, false, false, false, a, false]
  | Sym.S st => [false, false, false, true, st, false]
  | Sym.P x => [false, false, false, false, x, false]
  | s => enc s

/-- The driver symbols of one word symbol: its encoding, every bit with act
`false` (the wrapped passes make no choices). -/
def symBitsF (s : Sym) : List (Bool × Bool) := (encF s).map fun b => (b, false)

/-- The driver symbols of a word. -/
def bitsF (w : List Sym) : List (Bool × Bool) := w.flatMap symBitsF

@[simp] theorem bitsF_nil : bitsF [] = [] := rfl

theorem bitsF_cons (s : Sym) (l : List Sym) : bitsF (s :: l) = symBitsF s ++ bitsF l := by
  simp [bitsF]

theorem bitsF_append (l1 l2 : List Sym) : bitsF (l1 ++ l2) = bitsF l1 ++ bitsF l2 := by
  simp [bitsF, List.flatMap_append]

/-- Lookup in a code table. -/
def lookupCode {α : Type} [DecidableEq α] (ct : List (α × ℕ)) (g : α) : Option ℕ :=
  (ct.find? fun x => decide (x.1 = g)).map Prod.snd

theorem mem_of_lookupCode {α : Type} [DecidableEq α] {ct : List (α × ℕ)} {g : α} {c : ℕ}
    (h : lookupCode ct g = some c) : (g, c) ∈ ct := by
  unfold lookupCode at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hx
  have heq := List.find?_some hx
  simp only [decide_eq_true_eq] at heq
  rw [← heq]
  exact hmem

/-- Every step of the scan of a word is admissible. -/
def AdmRun {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool) : σ → List Sym → Prop
  | _, [] => True
  | q, s :: w => adm q s = true ∧ AdmRun step adm (step q s).2 w

/-- A phase of the wrapper grammar: `(tag, field, seen)`. -/
abbrev Ph := ℕ × ℕ × Bool

/-- The error sink of the grammar. -/
def phBad : Ph := (6, 0, false)

/-- **The wrapper grammar** (`strip_grammar.step`, phases `D`, `CB_SEP`, `CB`,
`BODY`, `TAIL`, `FINAL`): two digits; then `S`; then fifteen counter fields,
each a nonempty run of counter pairs closed by an unmarked `S` (the fifteenth
`S` opens the body); the body (digits, headers, segment headers, flags) up to
the next `S`; a nonempty run of probe bits; `S`; then only `E`.  `E` never
changes the phase; everything else is the error sink. -/
def phStep (p : Ph) : Sym → Ph
  | Sym.E => p
  | Sym.D _ =>
      if p.1 = 0 then (if p.2.1 = 0 then (0, 1, false) else (1, 0, false))
      else if p.1 = 3 then p else phBad
  | Sym.S true => phBad
  | Sym.S false =>
      if p.1 = 1 then (2, 1, false)
      else if p.1 = 2 ∧ p.2.2 = true then
        (if p.2.1 < 15 then (2, p.2.1 + 1, false) else (3, 0, false))
      else if p.1 = 3 then (4, 0, false)
      else if p.1 = 4 ∧ p.2.2 = true then (5, 0, false) else phBad
  | Sym.cnt _ _ => if p.1 = 2 then (2, p.2.1, true) else phBad
  | Sym.P _ => if p.1 = 4 then (4, 0, true) else phBad
  | Sym.B _ _ => if p.1 = 3 then p else phBad
  | Sym.SEG _ => if p.1 = 3 then p else phBad
  | Sym.flag _ _ _ => if p.1 = 3 then p else phBad

/-- The initial phase. -/
def ph0 : Ph := (0, 0, false)

/-- The final phase. -/
def phFin : Ph := (5, 0, false)

/-- The grammar accepts every step of a word (never enters the sink). -/
def PhRun : Ph → List Sym → Prop
  | _, [] => True
  | p, s :: w => phStep p s ≠ phBad ∧ PhRun (phStep p s) w

theorem phRun_append : ∀ (p : Ph) (u v : List Sym),
    PhRun p u → PhRun (u.foldl phStep p) v → PhRun p (u ++ v)
  | _, [], _, _, h => h
  | p, s :: u, v, h1, h2 => ⟨h1.1, phRun_append _ u v h1.2 h2⟩

/-- A B2 scan run in parallel with the wrapper grammar. -/
def gstep {σ : Type} (step : σ → Sym → Sym × σ) (g : Ph × σ) (s : Sym) : Sym × (Ph × σ) :=
  ((step g.2 s).1, (phStep g.1 s, (step g.2 s).2))

/-- A product step is admissible when the grammar accepts it and the scan does. -/
def admG {σ : Type} (adm : σ → Sym → Bool) (g : Ph × σ) (s : Sym) : Bool :=
  !(decide (phStep g.1 s = phBad)) && adm g.2 s

/-- The key of the product at `E`: the scan's key in the final phase, no key
otherwise. -/
def keyG {σ : Type} (key : σ → Key) (g : Ph × σ) : Key :=
  if g.1 = phFin then key g.2 else Key.dormant

theorem scan_gstep {σ : Type} (step : σ → Sym → Sym × σ) :
    ∀ (w : List Sym) (p : Ph) (q : σ),
      scan (gstep step) (p, q) w = ((scan step q w).1, (w.foldl phStep p, (scan step q w).2))
  | [], _, _ => rfl
  | s :: w, p, q => by
      have ih := scan_gstep step w (phStep p s) (step q s).2
      simp only [scan, List.foldl_cons]
      show ((step q s).1 :: (scan (gstep step) (phStep p s, (step q s).2) w).1,
          (scan (gstep step) (phStep p s, (step q s).2) w).2) = _
      rw [ih]

theorem admRun_gstep {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool) :
    ∀ (w : List Sym) (p : Ph) (q : σ), PhRun p w → AdmRun step adm q w →
      AdmRun (gstep step) (admG adm) (p, q) w
  | [], _, _, _, _ => trivial
  | s :: w, p, q, h1, h2 => by
      refine ⟨?_, admRun_gstep step adm w _ _ h1.2 h2.2⟩
      simp [admG, h1.1, h2.1]

namespace Data

variable (D : Data)

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- The symbol check at one code: every admissible symbol of the alphabet is
scanned to the code of the next state, writing the encoding of the output. -/
def rowCheckB (ct : List (σ × ℕ)) (x : σ × ℕ) : Bool :=
  alpha.all fun s => !adm x.1 s ||
    match lookupCode ct (step x.1 s).2 with
    | none => false
    | some c' => D.tableScan x.2 (symBitsF s) == (c', encF (step x.1 s).1)

/-- **The symbol check** at every code of the table. -/
def scanCheckB (ct : List (σ × ℕ)) : Bool := ct.all (D.rowCheckB step adm alpha ct)

/-- The reset-key id `i` matches the word-level key `k`: the id `kid k` if it
has one, otherwise no live key. -/
def keyOK (kid : Key → Option ℕ) (k : Key) (i : ℕ) : Bool :=
  match kid k with
  | some j => i == j
  | none => !(D.liveKeys.contains i)

/-- **The end check**: from every code, `E` is copied and the reached state's
reset key matches the key the scan names. -/
def endScanCheckB (key : σ → Key) (kid : Key → Option ℕ) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => (D.tableScan x.2 (symBitsF Sym.E)).2 == encF Sym.E &&
    D.keyOK kid (key x.1) (D.keyOf (D.tableScan x.2 (symBitsF Sym.E)).1)

/-- **The header check**: the start state reads the header bit `1`, writes it,
and reaches the code of the initial scan state. -/
def headerScanCheckB (ct : List (σ × ℕ)) (start : ℕ) (q0 : σ) : Bool :=
  (D.pick start true false).1 && lookupCode ct q0 == some (D.pick start true false).2

theorem scanCheck_sound {ct : List (σ × ℕ)} (h : D.scanCheckB step adm alpha ct = true)
    {q : σ} {c : ℕ} (hc : lookupCode ct q = some c) {s : Sym} (hs : s ∈ alpha)
    (ha : adm q s = true) :
    ∃ c', lookupCode ct (step q s).2 = some c' ∧
      D.tableScan c (symBitsF s) = (c', encF (step q s).1) := by
  have h1 := List.all_eq_true.mp h _ (mem_of_lookupCode hc)
  have h2 := List.all_eq_true.mp h1 s hs
  simp only [ha, Bool.not_true, Bool.false_or] at h2
  cases hq : lookupCode ct (step q s).2 with
  | none => rw [hq] at h2; simp at h2
  | some c' =>
      rw [hq] at h2
      exact ⟨c', rfl, by simpa using h2⟩

/-- **The table scans an admissible word as the scan does**, from the code of
any state. -/
theorem table_scan {ct : List (σ × ℕ)} (h : D.scanCheckB step adm alpha ct = true) :
    ∀ (w : List Sym) (q : σ) (c : ℕ), (∀ s ∈ w, s ∈ alpha) → AdmRun step adm q w →
      lookupCode ct q = some c →
      ∃ cf, lookupCode ct (scan step q w).2 = some cf ∧
        D.tableScan c (bitsF w) = (cf, (scan step q w).1.flatMap encF) := by
  intro w
  induction w with
  | nil =>
      intro q c _ _ hc
      exact ⟨c, hc, rfl⟩
  | cons s w ih =>
      intro q c hw hadm hc
      obtain ⟨c1, hc1, hs⟩ := D.scanCheck_sound step adm alpha h hc (hw s (by simp)) hadm.1
      obtain ⟨cf, hcf, hrest⟩ :=
        ih (step q s).2 c1 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hadm.2 hc1
      refine ⟨cf, hcf, ?_⟩
      show D.tableScan c (bitsF (s :: w)) =
        (cf, ((step q s).1 :: (scan step (step q s).2 w).1).flatMap encF)
      rw [bitsF_cons, D.tableScan_append, hs]
      simp only [hrest, List.flatMap_cons]

/-- **The table computes a whole pass**: reading the header bit and the
encoding of an admissible word followed by `E` from the start state, the table
writes the header bit and the encoding of the scan's output, and ends in a
state whose reset key matches the key of the scan's final state. -/
theorem table_pass {ct : List (σ × ℕ)} {key : σ → Key} {kid : Key → Option ℕ} {start : ℕ}
    {q0 : σ} (h1 : D.scanCheckB step adm alpha ct = true)
    (h2 : D.endScanCheckB key kid ct = true) (h3 : D.headerScanCheckB ct start q0 = true)
    (hE : ∀ q, step q Sym.E = (Sym.E, q))
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hadm : AdmRun step adm q0 body) :
    (D.tableScan start ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: (scan step q0 (body ++ [Sym.E])).1.flatMap encF ∧
      D.keyOK kid (key (scan step q0 (body ++ [Sym.E])).2)
        (D.keyOf (tableRun D start ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  unfold headerScanCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨hwrite, hc0⟩ := h3
  obtain ⟨cf, hcf, hscan⟩ := D.table_scan step adm alpha h1 body q0 _ hb hadm hc0
  have hscanE : scan step q0 (body ++ [Sym.E]) =
      ((scan step q0 body).1 ++ [Sym.E], (scan step q0 body).2) :=
    scan_append_eq step (q1 := (scan step q0 body).2) rfl (by simp [scan, hE])
  have hend := List.all_eq_true.mp h2 _ (mem_of_lookupCode hcf)
  simp only [Bool.and_eq_true, beq_iff_eq] at hend
  obtain ⟨hEw, hEk⟩ := hend
  have hrun : ∀ l, tableRun D start ((true, false) :: l) =
      (D.tableScan (D.pick start true false).2 l).1 := by
    intro l; rw [D.tableScan_fst]; rfl
  have hbits : bitsF (body ++ [Sym.E]) = bitsF body ++ symBitsF Sym.E := by
    rw [bitsF_append]; simp [bitsF]
  rw [hscanE, hbits]
  refine ⟨?_, ?_⟩
  · simp only [tableScan, hwrite, List.cons.injEq, true_and]
    rw [D.tableScan_append, hscan]
    simp only [hEw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [hrun, D.tableScan_append, hscan]
    exact hEk

end Generic

/-- **The table computes a wrapped pass.**  For a B2 scan `step` (which copies
`E`), with the checks made on a code table of the product `gstep step`: on a
word the grammar accepts from `ph0` and reaches the final phase with, whose
symbols are in the alphabet and on which the scan is admissible, the table
writes the header bit and the encoding of the scan's output, and ends in a
state whose reset key matches the scan's own key. -/
theorem wrapped_pass {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ)
    (adm : σ → Sym → Bool) (alpha : List Sym) {ct : List ((Ph × σ) × ℕ)} {key : σ → Key}
    {kid : Key → Option ℕ} {start : ℕ} {q0 : σ}
    (h1 : D.scanCheckB (gstep step) (admG adm) alpha ct = true)
    (h2 : D.endScanCheckB (keyG key) kid ct = true)
    (h3 : D.headerScanCheckB ct start (ph0, q0) = true)
    (hE : ∀ q, step q Sym.E = (Sym.E, q))
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun step adm q0 body) :
    (D.tableScan start ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: (scan step q0 (body ++ [Sym.E])).1.flatMap encF ∧
      D.keyOK kid (key (scan step q0 (body ++ [Sym.E])).2)
        (D.keyOf (tableRun D start ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  have hE' : ∀ g, gstep step g Sym.E = (Sym.E, g) := by
    intro g; simp [gstep, hE, phStep]
  obtain ⟨hw, hk⟩ := D.table_pass (gstep step) (admG adm) alpha h1 h2 h3 hE' body hb
    (admRun_gstep step adm body ph0 q0 hph hadm)
  rw [scan_gstep] at hw hk
  refine ⟨hw, ?_⟩
  have : (body ++ [Sym.E]).foldl phStep ph0 = phFin := by
    rw [List.foldl_append, hfin]; rfl
  simpa [keyG, this] using hk

end Data

/-- **The R5 layout of the content**: fifteen counter fields, each nonempty,
and a nonempty probe block (`strip_grammar.step`: the fifteenth `S` of `CB`
opens the body; a field and the probe block must each carry a bit). -/
def Framed (c : Content) : Prop :=
  c.cb.length = 15 ∧ (∀ x ∈ c.cb, x ≠ []) ∧ c.probe ≠ []

/-- The carried word without its final `E`. -/
def rowF (c : Content) (mk : Marks) : List Sym :=
  preSyms c mk ++
    (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
      (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false]))

theorem render_eq_rowF (c : Content) (mk : Marks) : render c mk = rowF c mk ++ [Sym.E] := by
  simp [render, rowF, postSyms]

/-- The phase before counter field `i + 1`. -/
def phI (i : ℕ) : Ph := if i = 0 then (1, 0, false) else (2, i, true)

theorem phRun_const (p : Ph) : ∀ (l : List Sym), (∀ x ∈ l, phStep p x = p) → p ≠ phBad →
    PhRun p l ∧ l.foldl phStep p = p
  | [], _, _ => ⟨trivial, rfl⟩
  | s :: l, h, hp => by
      have hs := h s (by simp)
      have ih := phRun_const p l (fun x hx => h x (List.mem_cons_of_mem _ hx)) hp
      simp only [PhRun, List.foldl_cons, hs]
      exact ⟨⟨hp, ih.1⟩, ih.2⟩

theorem phRun_cnts (f : ℕ) : ∀ (l : List (Bool × Bool)) (seen : Bool), l ≠ [] →
    PhRun (2, f, seen) (l.map fun x => Sym.cnt x.1 x.2) ∧
      (l.map fun x => Sym.cnt x.1 x.2).foldl phStep (2, f, seen) = (2, f, true)
  | [], _, h => absurd rfl h
  | x :: l, seen, _ => by
      have hc := phRun_const (2, f, true) (l.map fun x => Sym.cnt x.1 x.2)
        (fun y hy => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          simp [phStep]) (by simp [phBad])
      simp only [List.map_cons, PhRun, List.foldl_cons]
      have : phStep (2, f, seen) (Sym.cnt x.1 x.2) = (2, f, true) := by simp [phStep]
      rw [this]
      exact ⟨⟨by simp [phBad], hc.1⟩, hc.2⟩

theorem phRun_cbSyms : ∀ (cs : List (List (Bool × Bool))) (i : ℕ), (∀ x ∈ cs, x ≠ []) →
    i + cs.length ≤ 15 →
    PhRun (phI i) (cbSyms none i cs) ∧ (cbSyms none i cs).foldl phStep (phI i) = phI (i + cs.length)
  | [], i, _, _ => ⟨trivial, by simp [cbSyms]⟩
  | c :: cs, i, hne, hlen => by
      simp only [List.length_cons] at hlen
      have hS : phStep (phI i) (Sym.S false) = (2, i + 1, false) := by
        unfold phI
        split_ifs with h0
        · subst h0; rfl
        · have : i < 15 := by omega
          simp [phStep, this]
      have h1 := phRun_cnts (i + 1) c false (hne c (by simp))
      have h2 := phRun_cbSyms cs (i + 1) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (by omega)
      have hI : phI (i + 1) = (2, i + 1, true) := by simp [phI]
      rw [hI] at h2
      have hd : decide ((none : Option ℕ) = some i) = false := by simp
      simp only [cbSyms, hd, List.cons_append]
      refine ⟨⟨by rw [hS]; simp [phBad], ?_⟩, ?_⟩
      · rw [hS]
        exact phRun_append _ _ _ h1.1 (by rw [h1.2]; exact h2.1)
      · simp only [List.foldl_cons, hS, List.foldl_append, h1.2, h2.2, List.length_cons]
        rw [show i + 1 + cs.length = i + (cs.length + 1) by omega]

/-- Every symbol of the records is a header or a segment symbol. -/
theorem phStep_body_rec (c : Content) (mk : Marks) :
    ∀ x ∈ (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
      recsFrom c mk 1 c.n), phStep (3, 0, false) x = (3, 0, false) := by
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c mk r k, phStep (3, 0, false) x = (3, 0, false) := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [phStep]
        · have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, phStep]
        · exact ih (r + 1) x hx
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · simp [phStep]
  · exact hrec _ _ x hx

/-- **Every carried word of the R5 layout is accepted by the wrapper grammar**
and ends in the final phase (for marks without `S*`). -/
theorem render_phRun (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) :
    PhRun ph0 (rowF c mk) ∧ (rowF c mk).foldl phStep ph0 = phFin := by
  obtain ⟨hlen, hne, hpr⟩ := hc
  -- the prefix `D D · CB · S`
  have hD : ∀ a b : Bool, PhRun ph0 [Sym.D a, Sym.D b] ∧
      [Sym.D a, Sym.D b].foldl phStep ph0 = phI 0 := by
    intro a b; refine ⟨⟨by simp [ph0, phStep, phBad], by simp [ph0, phStep, phBad], trivial⟩, ?_⟩
    simp [ph0, phStep, phI]
  have hcb := phRun_cbSyms c.cb 0 hne (by omega)
  rw [hlen, Nat.zero_add] at hcb
  have hS15 : phStep (phI 15) (Sym.S false) = (3, 0, false) := by simp [phI, phStep]
  have hpre : PhRun ph0 (preSyms c mk) ∧ (preSyms c mk).foldl phStep ph0 = (3, 0, false) := by
    simp only [preSyms, hs]
    obtain ⟨h1, h2⟩ := hD c.dig.1 c.dig.2
    refine ⟨phRun_append _ _ _ (phRun_append _ _ _ h1 (by rw [h2]; exact hcb.1)) ?_, ?_⟩
    · rw [List.foldl_append, h2, hcb.2]
      exact ⟨by rw [hS15]; simp [phBad], trivial⟩
    · rw [List.foldl_append, List.foldl_append, h2, hcb.2]
      simpa using hS15
  -- the records
  have hbody := phRun_const (3, 0, false) _ (phStep_body_rec c mk) (by simp [phBad])
  -- the tail `S · P · S`
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hpr
  have hP := phRun_const (4, 0, true) (xs.map Sym.P) (fun y hy => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; simp [phStep]) (by simp [phBad])
  have htail : PhRun (3, 0, false) (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false])) ∧
      (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false])).foldl phStep (3, 0, false) =
        phFin := by
    rw [hx]
    have e1 : phStep (3, 0, false) (Sym.S false) = (4, 0, false) := by simp [phStep]
    have e2 : phStep (4, 0, false) (Sym.P x) = (4, 0, true) := by simp [phStep]
    have e3 : phStep (4, 0, true) (Sym.S false) = phFin := by simp [phStep, phFin]
    refine ⟨?_, ?_⟩
    · show PhRun (3, 0, false) (Sym.S false :: (Sym.P x :: (xs.map Sym.P ++ [Sym.S false])))
      refine ⟨by rw [e1]; simp [phBad], ?_⟩
      rw [e1]
      refine ⟨by rw [e2]; simp [phBad], ?_⟩
      rw [e2]
      exact phRun_append _ _ _ hP.1
        (by rw [hP.2]; exact ⟨by rw [e3]; simp [phFin, phBad], trivial⟩)
    · show List.foldl phStep (3, 0, false)
        (Sym.S false :: (Sym.P x :: (xs.map Sym.P ++ [Sym.S false]))) = phFin
      rw [List.foldl_cons, e1, List.foldl_cons, e2, List.foldl_append, hP.2]
      simpa using e3
  unfold rowF
  refine ⟨phRun_append _ _ _ (phRun_append _ _ _ hpre.1 (by rw [hpre.2]; exact hbody.1))
    (by rw [List.foldl_append, hpre.2, hbody.2]; exact htail.1), ?_⟩
  rw [List.foldl_append, List.foldl_append, hpre.2, hbody.2, htail.2]

/-- The auxiliary symbols the wrapper reads: the four counter pairs, the
unmarked separator and the two probe bits. -/
def auxAlphabet : List Sym :=
  [Sym.cnt false false, Sym.cnt false true, Sym.cnt true false, Sym.cnt true true, Sym.S false,
    Sym.P false, Sym.P true]

/-- All twelve flags. -/
def flagAlphabet : List Sym :=
  [Mark.n, Mark.y, Mark.f].flatMap fun m =>
    [Sym.flag m false false, Sym.flag m false true, Sym.flag m true false, Sym.flag m true true]

theorem flag_mem (m : Mark) (e t : Bool) :
    Sym.flag m e t ∈ flagAlphabet := by
  cases m <;> cases e <;> cases t <;> simp [flagAlphabet]

/-- Membership of every symbol of `rowF` in an alphabet, from membership of the
digits, the auxiliary symbols, the headers the marks draw, and the segment
symbols. -/
theorem rowF_mem (alpha : List Sym) (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hD : ∀ x, Sym.D x ∈ alpha) (haux : ∀ x ∈ auxAlphabet, x ∈ alpha)
    (hB : ∀ st r, Sym.B st (decide (mk.bdag = some r)) ∈ alpha)
    (hseg : ∀ x, InSeg x → x ∈ alpha) : ∀ x ∈ rowF c mk, x ∈ alpha := by
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈ alpha := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · exact haux _ (by simp [auxAlphabet])
        · exact haux _ (by cases y.1 <;> cases y.2 <;> simp [auxAlphabet])
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c mk r k, x ∈ alpha := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · exact hB _ r
        · exact hseg x (inSeg_segsOf c _ _ _ r x hx)
        · exact ih (r + 1) x hx
  intro x hx
  simp only [rowF, preSyms, hs, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; exact haux _ (by cases y <;> simp [auxAlphabet]))
    | (subst h; first | exact hD _ | exact hB _ 0 | exact haux _ (by simp [auxAlphabet]))

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SiteIndex
section

set_option autoImplicit false

namespace Tile.Construction.Select.SiteIndex

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- The bit row of a word. -/
def bits (l : List Sym) : List Bool := l.flatMap encF

@[simp] theorem bits_nil : bits [] = [] := rfl

theorem bits_cons (x : Sym) (l : List Sym) : bits (x :: l) = encF x ++ bits l := by
  simp [bits]

theorem bits_append (l₁ l₂ : List Sym) : bits (l₁ ++ l₂) = bits l₁ ++ bits l₂ := by
  simp [bits, List.flatMap_append]

theorem encF_flag_len (m : Mark) (e t : Bool) : (encF (Sym.flag m e t)).length = 6 := rfl

theorem len_flagSyms (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark), (bits (flagSyms L em t i ms)).length = 6 * ms.length
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      rw [flagSyms, bits_cons, List.length_append, len_flagSyms L em t (i + 1) ms,
        encF_flag_len]
      simp; ring

theorem len_cbSyms (ss : Option ℕ) (w : ℕ) :
    ∀ (i : ℕ) (cs : List (List (Bool × Bool))), (∀ x ∈ cs, x.length = w) →
      (bits (cbSyms ss i cs)).length = cs.length * (6 + 12 * w)
  | _, [], _ => by simp [cbSyms]
  | i, c :: cs, h => by
      rw [cbSyms, bits_cons, bits_append, List.length_append, List.length_append,
        len_cbSyms ss w (i + 1) cs (fun x hx => h x (by simp [hx]))]
      have hc : (bits (c.map fun x => Sym.cnt x.1 x.2)).length = 12 * c.length := by
        clear h
        induction c with
        | nil => simp
        | cons y ys ih => rw [List.map_cons, bits_cons, List.length_append, ih]; simp [encF]; ring
      rw [hc, h c (by simp)]
      simp [encF]; ring

theorem len_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : (bits (segSyms c live em t r s)).length = 6 + 6 * (c.tab r s).length := by
  rw [segSyms, bits_cons, List.length_append, len_flagSyms]; rfl

theorem len_recSyms (c : Content) (hwf : c.WF) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) :
    (bits (recSyms c mk r)).length = 30 + 24 * c.n := by
  rw [recSyms, bits_cons, segsOf]
  simp only [bits_append, List.length_append, len_segSyms, hwf r _ hr.1 hr.2]
  simp [encF, enc]; ring

theorem len_recsFrom (c : Content) (hwf : c.WF) (mk : Marks) :
    ∀ (k a : ℕ), 1 ≤ a → a + k ≤ c.n + 1 →
      (bits (recsFrom c mk a k)).length = k * (30 + 24 * c.n)
  | 0, a, _, _ => by simp [recsFrom]
  | k + 1, a, ha, hk => by
      rw [recsFrom, bits_append, List.length_append, len_recSyms c hwf mk a ⟨ha, by omega⟩,
        len_recsFrom c hwf mk k (a + 1) (by omega) (by omega)]
      ring

end Tile.Construction.Select.SiteIndex



end

-- source: Tile.Construction.Select.Fits
section

set_option autoImplicit false

namespace Tile.Construction.Select.Fits

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append len_cbSyms len_recsFrom)

open Tile.Simulation

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The slot box. -/
def InBox (c : Position 3) : Prop :=
  -60 ≤ c 0 ∧ c 0 ≤ 60 ∧ -60 ≤ c 1 ∧ c 1 ≤ 120 ∧ -60 ≤ c 2 ∧ c 2 ≤ 60

instance (c : Position 3) : Decidable (InBox c) := by unfold InBox; infer_instance

theorem len_bits_P : ∀ l : List Bool, (bits (l.map Sym.P)).length = 6 * l.length
  | [] => rfl
  | b :: l => by
      rw [List.map_cons, bits_cons, List.length_append, len_bits_P l]
      simp [encF]; ring

theorem len_render (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) :
    1 + (bits (render c mk)).length = Tile.Construction.Model.Scale.wordLength c.n w
        c.probe.length := by
  simp only [render, preSyms, postSyms, bits_append, bits_cons, List.length_append,
    len_recsFrom c hwf mk c.n 1 le_rfl (by omega), len_cbSyms mk.sstar w 0 c.cb hw,
    hcb, len_bits_P]
  simp [bits, encF, enc, Tile.Construction.Model.Scale.wordLength]
  ring

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Select.Fits



end


