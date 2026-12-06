-- Prove2me | Definitions.hex_c6.hex_e7.Def_Tile_Construction_Select_TraceTable
-- name    : Tile_Construction_Select_TraceTable
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:37:52.931773+00:00
-- url     : https://prove2.me/theorems/c6e7efa4-cd5a-404d-bcb2-6eee5a25a446
-- title:
--   Tile.Construction.Select.TraceTable
-- statement:
--   The SELECT trace fact of the four even tables.
--
--   Definition layer of module `Tile.Construction.Select.TraceTable` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/TraceTable.lean

import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- An option path of the table along a bit list, never leaving a live state. -/
inductive OptPath (D : Data) : ℕ → List Bool → ℕ → Prop
  | nil (s : ℕ) : OptPath D s [] s
  | cons (s : ℕ) (b : Bool) (bs : List Bool) (t : ℕ) (r : Row) (hr : r ∈ D.rows) (hs : r.s = s)
      (hb : r.b = b) (hk : 4 ≤ D.keyOf s) (h : OptPath D r.t bs t) : OptPath D s (b :: bs) t

/-- `Tile.Construction.Select.WordTrace.SelTraceFact T` with `T.base.data`, `T.selStart`,
`T.selCode` as parameters. -/
structure TraceFact (D : Data) (selStart : ℕ) (selCode : SelCode) : Prop where
  header : ∀ t, OptPath D selStart [true] t →
    ∃ x ∈ selCode, x.1.1 = ph0 ∧ x.2 = t
  codes : ∀ x ∈ selCode, 4 ≤ D.keyOf x.2
  scan : ∀ x ∈ selCode, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ (k : ℕ) (t : ℕ), k ≤ (encF s).length → OptPath D x.2 ((encF s).take k) t →
      (1 ≤ k → 4 ≤ D.keyOf t) ∧
      (k = (encF s).length → ∃ y ∈ selCode, y.1.1 = phStep x.1.1 s ∧ y.2 = t)
  final : ∀ x ∈ selCode, ∀ (k t : ℕ), 1 ≤ k → k < (encF Sym.E).length →
    OptPath D x.2 ((encF Sym.E).take k) t → 4 ≤ D.keyOf t
  start : 4 ≤ D.keyOf selStart

/-- One bit from a set of states, through non-live states only. -/
def stepSet (t : T Rec) (S : List ℕ) (b : Bool) : List ℕ :=
  S.flatMap fun s => if 4 ≤ keyT t s then (optsT t s b).map Prod.snd else []

/-- A bit list from a set of states. -/
def runSet (t : T Rec) : List ℕ → List Bool → List ℕ
  | S, [] => S
  | S, b :: bs => runSet t (stepSet t S b) bs

/-- `c` is the state of a code of phase `p`. -/
def isCode (selCode : SelCode) (p : Ph) (c : ℕ) : Bool :=
  selCode.any fun y => decide (y.1.1 = p) && decide (y.2 = c)

/-- The scan clause of one code and one symbol. -/
def scanOK (t : T Rec) (selCode : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ)
    (s : Sym) : Bool :=
  decide (phStep x.1.1 s = phBad) ||
    (List.range ((encF s).length + 1)).all fun k =>
      (runSet t [x.2] ((encF s).take k)).all fun u =>
        (decide (k < 1) || decide (4 ≤ keyT t u)) &&
        (!decide (k = (encF s).length) || isCode selCode (phStep x.1.1 s) u)

/-- The final clause of one code. -/
def finalOK (t : T Rec) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) : Bool :=
  (List.range (encF Sym.E).length).all fun k =>
    decide (k < 1) || (runSet t [x.2] ((encF Sym.E).take k)).all fun u => decide (4 ≤ keyT t u)

/-- **The trace check of a table.** -/
def traceCheck (t : T Rec) (selStart : ℕ) (selCode : SelCode) : Bool :=
  (runSet t [selStart] [true]).all (isCode selCode ph0) &&
  selCode.all (fun x => decide (4 ≤ keyT t x.2)) &&
  selCode.all (fun x => selAlphabetF.all (scanOK t selCode x)) &&
  selCode.all (finalOK t) &&
  decide (4 ≤ keyT t selStart)

/-- The `(phase, signature)` code table of a generated `selCode` (as `BF.selCodeS`). -/
def codeOf (l : List ((ℕ × ℕ × Bool) × (Bool × Bool × Bool × Bool) × ℕ)) : SelCode :=
  l.map fun x => ((x.1, x.2.1), x.2.2)

end Tile.Construction.Select.TraceTable


