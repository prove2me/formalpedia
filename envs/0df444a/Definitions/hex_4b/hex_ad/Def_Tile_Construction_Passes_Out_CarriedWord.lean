-- Prove2me | Definitions.hex_4b.hex_ad.Def_Tile_Construction_Passes_Out_CarriedWord
-- name    : Tile_Construction_Passes_Out_CarriedWord
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:26:26.329677+00:00
-- url     : https://prove2.me/theorems/4badbbd0-db78-4946-8bf4-c1fbbd826a70
-- title:
--   Tile.Construction.Passes.Out.CarriedWord
-- statement:
--   Word semantics of the carried-word protocol (ROUND3 §1.6, §6.3, §6.8–6.10; R4 §6.10–6.11).
--
--   Definition layer of module `Tile.Construction.Passes.Out.CarriedWord` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/CarriedWord.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_02.hex_83.Def_Tile_Construction_Encoding_SideEncoder
import Definitions.hex_fa.hex_51.Def_Tile_Construction_Encoding_SelectionAutomaton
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

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- One symbol of the carried word `R` (ROUND3 §1.6).  The six-bit encoding
of `b2.py` (`p0` structural, `p1p2p3` kind or flag bits, `p4` mark, `p5` the
time-shared `B†`) is layout; here each kind is a constructor. -/
inductive Sym
  /-- a digit of the relative turn `k` -/
  | D (x : Bool)
  /-- one interleaved counter bit pair: `b` pristine, `a` working -/
  | cnt (b a : Bool)
  /-- a separator; `star` is the mark `S*` -/
  | S (star : Bool)
  /-- a record header; `star` is `B*`, `dag` is `B†` -/
  | B (star dag : Bool)
  /-- a segment header; `live` is the mark `LIVE` -/
  | SEG (live : Bool)
  /-- a flag: Figure-13 mark `m`, working marks EM and T -/
  | flag (m : Mark) (em t : Bool)
  /-- a pristine probe-counter bit -/
  | P (x : Bool)
  /-- end of the word -/
  | E
  deriving DecidableEq, Repr

/-- The key a pass exposes at `E`, i.e. the start state of the next pass
(`δ(E) = END(…)` in ROUND3).  `dormant` has no receiver. -/
inductive Key
  | ALIGN
  | PACE
  | OUT
  | LIFT
  | HALT
  | dormant
  deriving DecidableEq, Repr

/-- The static content of a carried word: everything except the working marks.
`tab r s` is the flag list of segment `s` (N, E, S, W = 0, 1, 2, 3) of record
`r`; only `1 ≤ r ≤ n` is ever laid out. -/
structure Content where
  /-- the number of target tiles -/
  n : ℕ
  /-- the two relative-turn digits -/
  dig : Bool × Bool
  /-- the stage counters of `CB`, in word order, as `(b, a)` bit pairs -/
  cb : List (List (Bool × Bool))
  /-- the Figure-13 marks of each segment of each record -/
  tab : ℕ → Fin 4 → List Mark
  /-- the probe counter `P` -/
  probe : List Bool

/-- The working marks of a carried word, by position.  `sstar` counts the
`S` symbols of `CB`; `bstar`, `bdag` are record indices (`0` = `B0`);
`live` is `(record, segment)`; `em`, `t` are ordinals inside the LIVE
segment. -/
structure Marks where
  sstar : Option ℕ
  bstar : Option ℕ
  bdag : Option ℕ
  live : Option (ℕ × Fin 4)
  em : Option ℕ
  t : Option ℕ

/-- The value `k = 2·d₀ + d₁` of the two relative-turn digits. -/
def digVal (dig : Bool × Bool) : ℕ :=
  2 * (if dig.1 then 1 else 0) + (if dig.2 then 1 else 0)

/-- The `CB` block (ROUND3 §1.6, 修订 4, pre-counter ABI):
`CB = (S c_1)(S c_2)…`: counter `i` is its own `S` followed by its bit pairs;
that `S` is starred (`S*`, selecting counter `i`) iff `sstar = some i`.  This
is `trv.py` `full_word` (`.tilecc/rebuild/tables/design-round3/TRAVEL/trv.py`
~401–418: `[S(1 if idx in marks else 0)] + counter_syms(v, v, w)`). -/
def cbSyms (ss : Option ℕ) : ℕ → List (List (Bool × Bool)) → List Sym
  | _, [] => []
  | i, c :: cs =>
      Sym.S (decide (ss = some i)) :: (c.map (fun x => Sym.cnt x.1 x.2) ++ cbSyms ss (i + 1) cs)

/-- The flags of one segment, ordinals starting at `i`; EM and T are drawn
only inside a LIVE segment (`L = true`). -/
def flagSyms (L : Bool) (em t : Option ℕ) : ℕ → List Mark → List Sym
  | _, [] => []
  | i, m :: ms =>
      Sym.flag m (L && decide (em = some i)) (L && decide (t = some i)) ::
        flagSyms L em t (i + 1) ms

/-- One segment `SEG f…f` of record `r`. -/
def segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : List Sym :=
  Sym.SEG (decide (live = some (r, s))) ::
    flagSyms (decide (live = some (r, s))) em t 0 (c.tab r s)

/-- The four segments of record `r`, in the order N, E, S, W. -/
def segsOf (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ) :
    List Sym :=
  segSyms c live em t r 0 ++ segSyms c live em t r 1 ++ segSyms c live em t r 2 ++
    segSyms c live em t r 3

/-- Record `r ≥ 1`: its header, then its four segments. -/
def recSyms (c : Content) (mk : Marks) (r : ℕ) : List Sym :=
  Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)) ::
    segsOf c mk.live mk.em mk.t r

/-- Records `r, r+1, …, r+k-1`. -/
def recsFrom (c : Content) (mk : Marks) : ℕ → ℕ → List Sym
  | _, 0 => []
  | r, k + 1 => recSyms c mk r ++ recsFrom c mk (r + 1) k

/-- The part of the word before `B0`: `D D · CB · S`. -/
def preSyms (c : Content) (mk : Marks) : List Sym :=
  [Sym.D c.dig.1, Sym.D c.dig.2] ++ cbSyms mk.sstar 0 c.cb ++ [Sym.S false]

/-- The part of the word after the last record: `S · P · S · E`. -/
def postSyms (c : Content) : List Sym :=
  Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false, Sym.E])

/-- **The canonical layout of a carried word** (ROUND3 §1.6):
`D D · CB · S · B0 · (B ρ_1)…(B ρ_n) · S · P · S · E`. -/
def render (c : Content) (mk : Marks) : List Sym :=
  preSyms c mk ++
    (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
      postSyms c

/-- The well-formedness of the content used by the pass theorems: every
segment of every real record lists all `n` tiles (ROUND3 §1.6, `f_{r,d,1..n}`). -/
def Content.WF (c : Content) : Prop :=
  ∀ r s, 1 ≤ r → r ≤ c.n → (c.tab r s).length = c.n

/-- A deterministic pass: a Mealy machine read over the word left to right. -/
def scan {σ : Type} (f : σ → Sym → Sym × σ) : σ → List Sym → List Sym × σ
  | q, [] => ([], q)
  | q, s :: l => ((f q s).1 :: (scan f (f q s).2 l).1, (scan f (f q s).2 l).2)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

@[simp] theorem scan_nil (q : σ) : scan f q [] = ([], q) := rfl

theorem scan_cons_eq {q q1 q2 : σ} {s s' : Sym} {l o : List Sym}
    (h1 : f q s = (s', q1)) (h2 : scan f q1 l = (o, q2)) :
    scan f q (s :: l) = (s' :: o, q2) := by
  simp [scan, h1, h2]

theorem scan_append_eq {q q1 q2 : σ} {l1 l2 o1 o2 : List Sym}
    (h1 : scan f q l1 = (o1, q1)) (h2 : scan f q1 l2 = (o2, q2)) :
    scan f q (l1 ++ l2) = (o1 ++ o2, q2) := by
  induction l1 generalizing q o1 with
  | nil =>
      simp only [scan_nil, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simpa using h2
  | cons s l ih =>
      simp only [scan, Prod.mk.injEq] at h1
      obtain ⟨rfl, h1b⟩ := h1
      have := ih (q := (f q s).2) (o1 := (scan f (f q s).2 l).1)
        (Prod.ext rfl h1b)
      simp [scan, this]

/-- A scan that copies every symbol and keeps its state is the identity. -/
theorem scan_id {q : σ} {l : List Sym} (h : ∀ s ∈ l, f q s = (s, q)) :
    scan f q l = (l, q) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      exact scan_cons_eq f (h s (by simp)) (ih fun x hx => h x (by simp [hx]))

end Scan

/-- Symbols that no pass except OUT, LIFT_1 and PFX ever rewrites. -/
def Plain : Sym → Prop
  | Sym.D _ | Sym.cnt _ _ | Sym.S _ | Sym.P _ | Sym.E => True
  | _ => False

theorem plain_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    ∀ x ∈ cbSyms ss i cb, Plain x
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      intro x hx
      simp only [cbSyms, List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | hx
      · trivial
      · trivial
      · exact plain_cbSyms ss (i + 1) cs x hx

theorem plain_preSyms (c : Content) (mk : Marks) : ∀ x ∈ preSyms c mk, Plain x := by
  intro x hx
  simp only [preSyms, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl) | hx) | rfl
  · trivial
  · trivial
  · exact plain_cbSyms _ _ _ x hx
  · trivial

theorem plain_postSyms (c : Content) : ∀ x ∈ postSyms c, Plain x := by
  intro x hx
  simp only [postSyms, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨y, _, rfl⟩ | rfl | rfl <;> trivial

/-- Symbols inside a record after its header: segment headers and flags. -/
def InSeg : Sym → Prop
  | Sym.SEG _ | Sym.flag _ _ _ => True
  | _ => False

theorem inSeg_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L em t i ms, InSeg x
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · trivial
      · exact inSeg_flagSyms L em t (i + 1) ms x hx

theorem inSeg_segsOf (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ) :
    ∀ x ∈ segsOf c live em t r, InSeg x := by
  intro x hx
  simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
  rcases hx with (((rfl | hx) | (rfl | hx)) | (rfl | hx)) | (rfl | hx) <;>
    first | trivial | exact inSeg_flagSyms _ _ _ _ _ x hx

/-- The marks of the ALIGN/PACE phase: LIVE at `lv`, T at ordinal `j`, and the
given cursors. -/
def cursorMarks (lv : ℕ × Fin 4) (j : ℕ) (bstar bdag em : Option ℕ) : Marks :=
  ⟨none, bstar, bdag, some lv, em, some j⟩

/-- The state of an ALIGN pass. -/
structure AState where
  bst : ℕ
  em : ℕ
  live : Bool

/-- One symbol of an ALIGN pass (`b2.py:68-101`, without its error sink). -/
def alignStep (q : AState) : Sym → Sym × AState
  | Sym.B star dag =>
      if star then (Sym.B false dag, ⟨1, q.em, false⟩)
      else if q.bst = 1 then (Sym.B true dag, ⟨2, q.em, false⟩)
      else (Sym.B false dag, ⟨q.bst, q.em, false⟩)
  | Sym.SEG l => (Sym.SEG l, ⟨q.bst, q.em, l⟩)
  | Sym.flag m e t =>
      if q.live then
        if e then (Sym.flag m false t, ⟨q.bst, if t then 2 else 1, q.live⟩)
        else if q.em = 1 then (Sym.flag m true t, ⟨q.bst, 3, q.live⟩)
        else (Sym.flag m e t, q)
      else (Sym.flag m e t, q)
  | s => (s, q)

/-- The key of an ALIGN pass at `E` (`b2.py:94-100`): both cursors moved →
`ALIGN`; `B*` moved and FOUND → `PACE`. -/
def alignKey (q : AState) : Key :=
  if q.bst = 2 ∧ q.em = 2 then Key.PACE
  else if q.bst = 2 ∧ q.em = 3 then Key.ALIGN else Key.dormant

/-- One ALIGN pass: the rewritten word and the key it exposes. -/
def alignPass (w : List Sym) : List Sym × Key :=
  ((scan alignStep ⟨0, 0, false⟩ w).1, alignKey (scan alignStep ⟨0, 0, false⟩ w).2)

theorem alignStep_plain (q : AState) (s : Sym) (hs : Plain s) : alignStep q s = (s, q) := by
  cases s <;> simp_all [Plain, alignStep]

/-- The `B*` phase before record `r` when `B*` starts on record `m`. -/
def bph (m r : ℕ) : ℕ := if r ≤ m then 0 else if r = m + 1 then 1 else 2

/-- The EM phase before ordinal `i` of the LIVE segment when EM starts on
ordinal `m` and T is on ordinal `j`. -/
def emph (m j i : ℕ) : ℕ := if i ≤ m then 0 else if m = j then 2 else if i = m + 1 then 1 else 3

/-- Where EM goes: the next ordinal, or nowhere on FOUND. -/
def emNext (m j : ℕ) : Option ℕ := if m < j then some (m + 1) else none

theorem align_B (m r e : ℕ) (l dag : Bool) :
    alignStep ⟨bph m r, e, l⟩ (Sym.B (decide (some m = some r)) dag) =
      (Sym.B (decide (some (m + 1) = some r)) dag, ⟨bph m (r + 1), e, false⟩) := by
  simp only [alignStep, Option.some.injEq]
  unfold bph
  by_cases h4 : r ≤ m
  · by_cases h1 : m = r
    · subst h1; simp
    · simp [h1, h4, show ¬ m + 1 = r by omega, show r + 1 ≤ m by omega]
  · by_cases h2 : r = m + 1
    · subst h2; simp; omega
    · simp [show ¬ m = r by omega, show ¬ m + 1 = r by omega, h4, h2,
        show ¬ r + 1 ≤ m by omega, show ¬ r = m by omega]

theorem align_flags_live (b m j : ℕ) (hmj : m ≤ j) : ∀ (i : ℕ) (ms : List Mark),
    scan alignStep ⟨b, emph m j i, true⟩ (flagSyms true (some m) (some j) i ms) =
      (flagSyms true (emNext m j) (some j) i ms, ⟨b, emph m j (i + ms.length), true⟩)
  | i, [] => by simp [flagSyms]
  | i, x :: ms => by
      have ih := align_flags_live b m j hmj (i + 1) ms
      simp only [flagSyms]
      refine scan_cons_eq alignStep (q1 := ⟨b, emph m j (i + 1), true⟩) ?_ ?_
      · simp only [alignStep, Bool.true_and, Option.some.injEq, if_true]
        unfold emph emNext
        rcases lt_trichotomy i m with h | h | h
        · simp [show ¬ m = i by omega, show ¬ j = i by omega, show i ≤ m by omega] <;> omega
        · subst h
          by_cases hj : i = j
          · subst hj; simp <;> omega
          · simp [hj, show i < j by omega, Ne.symm hj] <;> omega
        · by_cases hi : i = m + 1
          · subst hi
            by_cases hj : m = j
            · subst hj; simp <;> omega
            · simp [hj, show m < j by omega] <;> omega
          · simp [show ¬ m = i by omega, show ¬ i ≤ m by omega, show ¬ i + 1 ≤ m by omega, hi]
            by_cases hj : m = j <;> simp [hj] <;> omega
      · rw [ih, show i + 1 + ms.length = i + (x :: ms).length by simp; omega]

theorem align_flags_dead (q : AState) (hq : q.live = false) (em t em' t' : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark),
      scan alignStep q (flagSyms false em t i ms) = (flagSyms false em' t' i ms, q)
  | i, [] => by simp [flagSyms]
  | i, x :: ms => by
      simp only [flagSyms]
      refine scan_cons_eq alignStep (q1 := q) ?_ (align_flags_dead q hq em t em' t' (i + 1) ms)
      simp [alignStep, hq]

theorem align_seg_dead (c : Content) (live : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (s : Fin 4) (b e : ℕ) (l : Bool) (h : live ≠ some (r, s)) :
    scan alignStep ⟨b, e, l⟩ (segSyms c live em t r s) =
      (segSyms c live em' t' r s, ⟨b, e, false⟩) := by
  have hd : decide (live = some (r, s)) = false := by simp [h]
  simp only [segSyms, hd]
  exact scan_cons_eq alignStep (q1 := ⟨b, e, false⟩) (by simp [alignStep])
    (align_flags_dead _ rfl _ _ _ _ 0 _)

theorem align_seg_live (c : Content) (r : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (b : ℕ)
    (l : Bool) :
    scan alignStep ⟨b, 0, l⟩ (segSyms c (some (r, s)) (some m) (some j) r s) =
      (segSyms c (some (r, s)) (emNext m j) (some j) r s,
        ⟨b, emph m j (c.tab r s).length, true⟩) := by
  simp only [segSyms, decide_true]
  refine scan_cons_eq alignStep (q1 := ⟨b, emph m j 0, true⟩) ?_ ?_
  · simp [alignStep, emph]
  · rw [align_flags_live b m j hmj 0, Nat.zero_add]

theorem align_segs_dead (c : Content) (live : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (b e : ℕ) (l : Bool) (h : ∀ s, live ≠ some (r, s)) :
    scan alignStep ⟨b, e, l⟩ (segsOf c live em t r) =
      (segsOf c live em' t' r, ⟨b, e, false⟩) := by
  unfold segsOf
  have H := fun (s' : Fin 4) (l : Bool) => align_seg_dead c live em t em' t' r s' b e l (h s')
  exact scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (H 0 l) (H 1 false)) (H 2 false))
    (H 3 false)

theorem align_segs_live (c : Content) (r : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (b : ℕ)
    (l : Bool) : ∃ l' : Bool,
    scan alignStep ⟨b, 0, l⟩ (segsOf c (some (r, s)) (some m) (some j) r) =
      (segsOf c (some (r, s)) (emNext m j) (some j) r,
        ⟨b, emph m j (c.tab r s).length, l'⟩) := by
  unfold segsOf
  have hne : ∀ s' : Fin 4, s' ≠ s → (some (r, s) : Option (ℕ × Fin 4)) ≠ some (r, s') := by
    intro s' h1 h2
    exact h1 (by simp at h2; exact h2.symm)
  have D := fun (s' : Fin 4) (hs : s' ≠ s) (e : ℕ) (l : Bool) =>
    align_seg_dead c (some (r, s)) (some m) (some j) (emNext m j) (some j) r s' b e l (hne s' hs)
  have L := align_seg_live c r s m j hmj b
  fin_cases s
  · exact ⟨false, scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (L l)
      (D 1 (by decide) _ _)) (D 2 (by decide) _ _)) (D 3 (by decide) _ _)⟩
  · exact ⟨false, scan_append_eq _ (scan_append_eq _ (scan_append_eq _
      (D 0 (by decide) _ _) (L false)) (D 2 (by decide) _ _)) (D 3 (by decide) _ _)⟩
  · exact ⟨false, scan_append_eq _ (scan_append_eq _ (scan_append_eq _
      (D 0 (by decide) _ _) (D 1 (by decide) _ _)) (L false)) (D 3 (by decide) _ _)⟩
  · exact ⟨true, scan_append_eq _ (scan_append_eq _ (scan_append_eq _
      (D 0 (by decide) _ _) (D 1 (by decide) _ _)) (D 2 (by decide) _ _)) (L false)⟩

/-- The EM phase before record `r`: nothing seen before the LIVE record `p`,
the end-of-segment phase after it. -/
def emR (p len m j r : ℕ) : ℕ := if r ≤ p then 0 else emph m j len

theorem align_rec (c : Content) (p : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (r : ℕ)
    (l : Bool) : ∃ l' : Bool,
    scan alignStep ⟨bph m r, emR p (c.tab p s).length m j r, l⟩
        (recSyms c (cursorMarks (p, s) j (some m) none (some m)) r) =
      (recSyms c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)) r,
        ⟨bph m (r + 1), emR p (c.tab p s).length m j (r + 1), l'⟩) := by
  simp only [recSyms, cursorMarks]
  by_cases hr : r = p
  · subst hr
    have h0 : emR r (c.tab r s).length m j r = 0 := by simp [emR]
    have h1 : emR r (c.tab r s).length m j (r + 1) = emph m j (c.tab r s).length := by
      simp [emR]
    rw [h0, h1]
    obtain ⟨l', hl'⟩ := align_segs_live c r s m j hmj (bph m (r + 1)) false
    exact ⟨l', scan_cons_eq alignStep (align_B m r 0 l _) hl'⟩
  · have he : emR p (c.tab p s).length m j (r + 1) = emR p (c.tab p s).length m j r := by
      unfold emR
      by_cases h : r < p
      · simp [show r + 1 ≤ p by omega, show r ≤ p by omega]
      · simp [show ¬ r + 1 ≤ p by omega, show ¬ r ≤ p by omega]
    rw [he]
    refine ⟨false, scan_cons_eq alignStep (align_B m r _ l _) ?_⟩
    refine align_segs_dead c _ _ _ _ _ r _ _ false ?_
    intro s' h
    simp at h
    exact hr h.1.symm

theorem align_recs (c : Content) (p : ℕ) (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) :
    ∀ (k r : ℕ) (l : Bool), ∃ l' : Bool,
    scan alignStep ⟨bph m r, emR p (c.tab p s).length m j r, l⟩
        (recsFrom c (cursorMarks (p, s) j (some m) none (some m)) r k) =
      (recsFrom c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)) r k,
        ⟨bph m (r + k), emR p (c.tab p s).length m j (r + k), l'⟩)
  | 0, r, l => ⟨l, by simp [recsFrom]⟩
  | k + 1, r, l => by
      obtain ⟨l1, h1⟩ := align_rec c p s m j hmj r l
      obtain ⟨l2, h2⟩ := align_recs c p s m j hmj k (r + 1) l1
      refine ⟨l2, ?_⟩
      simp only [recsFrom]
      rw [show r + (k + 1) = r + 1 + k by omega]
      exact scan_append_eq _ h1 h2

/-- **One ALIGN pass, both cases.**  On a word with LIVE at `(p, s)`, T on
ordinal `j`, and both cursors on `m ≤ j` (`B*` on record `m`, EM on ordinal
`m`), one ALIGN pass moves `B*` to record `m + 1` and either moves EM to
ordinal `m + 1` (key `ALIGN`, `m < j`) or clears it on FOUND (key `PACE`,
`m = j`).  Nothing else in the word changes.  The position of the LIVE record
`p` relative to record `m + 1` does not enter: the two cursors are updated at
disjoint symbol kinds and only the key reads both. -/
theorem align_one_pass (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (m j : ℕ) (hmj : m ≤ j) (hj : j < c.n) :
    alignPass (render c (cursorMarks (p, s) j (some m) none (some m))) =
      (render c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)),
        if m < j then Key.ALIGN else Key.PACE) := by
  have hlen : (c.tab p s).length = c.n := hwf p s hp1 hpn
  have hpre := scan_id alignStep (q := ⟨bph m 0, emR p (c.tab p s).length m j 0, false⟩)
    (l := preSyms c (cursorMarks (p, s) j (some m) none (some m)))
    (fun x hx => alignStep_plain _ x (plain_preSyms _ _ x hx))
  have hB0 := align_B m 0 (emR p (c.tab p s).length m j 0) false
    (decide ((none : Option ℕ) = some 0))
  obtain ⟨l', hrecs⟩ := align_recs c p s m j hmj c.n 1 false
  have he1 : emR p (c.tab p s).length m j 1 = emR p (c.tab p s).length m j 0 := by
    simp [emR, hp1]
  rw [he1] at hrecs
  simp only [Nat.zero_add] at hB0
  have hpost := scan_id alignStep
    (q := ⟨bph m (1 + c.n), emR p (c.tab p s).length m j (1 + c.n), l'⟩)
    (l := postSyms c) (fun x hx => alignStep_plain _ x (plain_postSyms _ x hx))
  have hall := scan_append_eq _ (scan_append_eq _ hpre (scan_cons_eq _ hB0 hrecs)) hpost
  have hq0 : (⟨bph m 0, emR p (c.tab p s).length m j 0, false⟩ : AState) = ⟨0, 0, false⟩ := by
    simp [bph, emR]
  rw [hq0] at hall
  have hall' : scan alignStep ⟨0, 0, false⟩ (render c
      (cursorMarks (p, s) j (some m) none (some m))) =
      (render c (cursorMarks (p, s) j (some (m + 1)) none (emNext m j)),
        ⟨bph m (1 + c.n), emR p (c.tab p s).length m j (1 + c.n), l'⟩) := hall
  simp only [alignPass, hall', Prod.mk.injEq, true_and]
  unfold alignKey bph emR emph
  rw [hlen]
  by_cases h : m < j
  · simp [show ¬ 1 + c.n ≤ m by omega, show ¬ 1 + c.n = m + 1 by omega,
      show ¬ 1 + c.n ≤ p by omega, show ¬ c.n ≤ m by omega, show ¬ m = j by omega,
      show ¬ c.n = m + 1 by omega, h]
  · have : m = j := by omega
    subst this
    simp [show ¬ 1 + c.n ≤ m by omega, show ¬ 1 + c.n = m + 1 by omega,
      show ¬ 1 + c.n ≤ p by omega, show ¬ c.n ≤ m by omega]

/-- `align_one_pass`, case `m < j`: both cursors advance and the key is
`ALIGN` (`the source analysis.md`, "align_one_pass_nonfound"). -/
theorem align_one_pass_nonfound (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (m j : ℕ) (hmj : m < j) (hj : j < c.n) :
    alignPass (render c (cursorMarks (p, s) j (some m) none (some m))) =
      (render c (cursorMarks (p, s) j (some (m + 1)) none (some (m + 1))), Key.ALIGN) := by
  rw [align_one_pass c hwf p hp1 hpn s m j hmj.le hj]
  simp [emNext, hmj]

/-- `align_one_pass`, case `m = j` (FOUND): `B*` lands on record `j + 1`, the
record of tile `j`; EM is gone; the key is `PACE`
(`the source analysis.md`, "align_one_pass_found"; `PACE` replaces v0's `OUT` after the
B† revision, ROUND3 6.9). -/
theorem align_one_pass_found (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) :
    alignPass (render c (cursorMarks (p, s) j (some j) none (some j))) =
      (render c (cursorMarks (p, s) j (some (j + 1)) none none), Key.PACE) := by
  rw [align_one_pass c hwf p hp1 hpn s j j le_rfl hj]
  simp [emNext]

/-- The state of a PACE pass. -/
structure PState where
  ds : Bool
  wk : ℕ

/-- One symbol of a PACE pass (`b2.py:103-124`, without its error sink). -/
def paceStep (q : PState) : Sym → Sym × PState
  | Sym.B star dag =>
      if star then (Sym.B false (if q.ds then dag else true), ⟨true, 1⟩)
      else if q.wk = 1 then (Sym.B true dag, ⟨q.ds || dag, 2⟩)
      else (Sym.B false dag, ⟨q.ds || dag, q.wk⟩)
  | s => (s, q)

/-- The key of a PACE pass: walker still pending at `E` ("no next `B`") →
`OUT`; walker placed → `PACE`. -/
def paceKey (q : PState) : Key :=
  if q.wk = 1 then Key.OUT else if q.wk = 2 then Key.PACE else Key.dormant

/-- One PACE pass. -/
def pacePass (w : List Sym) : List Sym × Key :=
  ((scan paceStep ⟨false, 0⟩ w).1, paceKey (scan paceStep ⟨false, 0⟩ w).2)

theorem paceStep_plain (q : PState) (s : Sym) (hs : Plain s) : paceStep q s = (s, q) := by
  cases s <;> simp_all [Plain, paceStep]

theorem paceStep_inSeg (q : PState) (s : Sym) (hs : InSeg s) : paceStep q s = (s, q) := by
  cases s <;> simp_all [InSeg, paceStep]

theorem pace_B (a w r : ℕ) (haw : a ≤ w) :
    paceStep ⟨decide (a < r), bph w r⟩
        (Sym.B (decide (some w = some r)) (decide ((if w = a then none else some a) = some r))) =
      (Sym.B (decide (some (w + 1) = some r)) (decide (some a = some r)),
        ⟨decide (a < r + 1), bph w (r + 1)⟩) := by
  simp only [paceStep, Option.some.injEq]
  unfold bph
  by_cases hwa : w = a
  · subst hwa
    rcases lt_trichotomy r w with h | h | h
    · simp [show ¬ w = r by omega, show r ≤ w by omega, show ¬ w < r by omega,
        show r + 1 ≤ w by omega, show ¬ w + 1 = r by omega, show ¬ w = r by omega]
    · subst h; simp
    · by_cases h2 : r = w + 1
      · subst h2; simp <;> omega
      · simp [show ¬ w = r by omega, show ¬ r ≤ w by omega, h2, show w < r by omega,
          show ¬ w + 1 = r by omega, show ¬ r + 1 ≤ w by omega, show ¬ r + 1 = w + 1 by
              omega] <;> omega
  · have hlt : a < w := by omega
    rcases lt_trichotomy r w with h | h | h
    · simp [hwa, show ¬ w = r by omega, show r ≤ w by omega, show r + 1 ≤ w by omega,
        show ¬ w + 1 = r by omega]
      by_cases har : a = r
      · subst har; simp
      · simp [har]; omega
    · subst h; simp [hwa, hlt, show ¬ a = r by omega] <;> omega
    · by_cases h2 : r = w + 1
      · subst h2; simp [hwa, show ¬ a = w + 1 by omega, show a < w + 1 by omega] <;> omega
      · simp [hwa, show ¬ w = r by omega, show ¬ r ≤ w by omega, h2, show a < r by omega,
          show ¬ a = r by omega, show ¬ w + 1 = r by omega, show ¬ r + 1 ≤ w by omega,
          show ¬ r + 1 = w + 1 by omega] <;> omega

theorem pace_rec (c : Content) (lv : ℕ × Fin 4) (j a w : ℕ) (haw : a ≤ w) (r : ℕ) :
    scan paceStep ⟨decide (a < r), bph w r⟩
        (recSyms c (cursorMarks lv j (some w) (if w = a then none else some a) none) r) =
      (recSyms c (cursorMarks lv j (some (w + 1)) (some a) none) r,
        ⟨decide (a < r + 1), bph w (r + 1)⟩) := by
  simp only [recSyms, cursorMarks]
  exact scan_cons_eq paceStep (pace_B a w r haw)
    (scan_id paceStep fun x hx => paceStep_inSeg _ x (inSeg_segsOf _ _ _ _ _ x hx))

theorem pace_recs (c : Content) (lv : ℕ × Fin 4) (j a w : ℕ) (haw : a ≤ w) :
    ∀ (k r : ℕ),
    scan paceStep ⟨decide (a < r), bph w r⟩
        (recsFrom c (cursorMarks lv j (some w) (if w = a then none else some a) none) r k) =
      (recsFrom c (cursorMarks lv j (some (w + 1)) (some a) none) r k,
        ⟨decide (a < r + k), bph w (r + k)⟩)
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom]
      rw [show r + (k + 1) = r + 1 + k by omega]
      exact scan_append_eq _ (pace_rec c lv j a w haw r) (pace_recs c lv j a w haw k (r + 1))

/-- A `B*` beyond the last record is no mark at all: the layout draws headers
`0 … n` only. -/
theorem recsFrom_bstar_beyond (c : Content) (mk : Marks) (b b' : Option ℕ)
    (h : ∀ r, r ≤ c.n → (b = some r ↔ b' = some r)) :
    ∀ (k r : ℕ), r + k ≤ c.n + 1 →
      recsFrom c { mk with bstar := b } r k = recsFrom c { mk with bstar := b' } r k
  | 0, r, _ => rfl
  | k + 1, r, hk => by
      simp only [recsFrom, recSyms]
      rw [recsFrom_bstar_beyond c mk b b' h k (r + 1) (by omega)]
      simp [h r (by omega)]

theorem render_bstar_beyond (c : Content) (mk : Marks) (b b' : Option ℕ)
    (h : ∀ r, r ≤ c.n → (b = some r ↔ b' = some r)) :
    render c { mk with bstar := b } = render c { mk with bstar := b' } := by
  simp only [render, preSyms]
  rw [recsFrom_bstar_beyond c mk b b' h c.n 1 (by omega)]
  simp [h 0 (by omega)]

/-- **One PACE pass.**  With `B†` due at record `a ≥ 1` (already there unless
this is the first PACE pass, `w = a`) and the walker `B*` on record
`w ≥ a`, one PACE pass leaves `B†` on record `a` exactly, moves `B*` to record
`w + 1` if there is one (key `PACE`), and otherwise removes it (key `OUT`,
the "no next `B`" test).  Flags, LIVE and T are copied. -/
theorem pace_one_pass (c : Content) (lv : ℕ × Fin 4) (j a w : ℕ) (haw : a ≤ w)
    (hw : w ≤ c.n) :
    pacePass (render c (cursorMarks lv j (some w) (if w = a then none else some a) none)) =
      (render c (cursorMarks lv j (if w < c.n then some (w + 1) else none) (some a) none),
        if w < c.n then Key.PACE else Key.OUT) := by
  have hpre := scan_id paceStep (q := ⟨decide (a < 0), bph w 0⟩)
    (l := preSyms c (cursorMarks lv j (some w) (if w = a then none else some a) none))
    (fun x hx => paceStep_plain _ x (plain_preSyms _ _ x hx))
  have hB0 := pace_B a w 0 haw
  have hrecs := pace_recs c lv j a w haw c.n 1
  simp only [Nat.zero_add] at hB0
  have hpost := scan_id paceStep (q := ⟨decide (a < 1 + c.n), bph w (1 + c.n)⟩)
    (l := postSyms c) (fun x hx => paceStep_plain _ x (plain_postSyms _ x hx))
  have hall := scan_append_eq _ (scan_append_eq _ hpre (scan_cons_eq _ hB0 hrecs)) hpost
  have hq0 : (⟨decide (a < 0), bph w 0⟩ : PState) = ⟨false, 0⟩ := by simp [bph]
  rw [hq0] at hall
  have hall' : scan paceStep ⟨false, 0⟩
      (render c (cursorMarks lv j (some w) (if w = a then none else some a) none)) =
      (render c (cursorMarks lv j (some (w + 1)) (some a) none),
        ⟨decide (a < 1 + c.n), bph w (1 + c.n)⟩) := hall
  simp only [pacePass, hall', Prod.mk.injEq]
  constructor
  · by_cases hwn : w < c.n
    · simp [hwn]
    · rw [if_neg hwn]
      exact render_bstar_beyond c (cursorMarks lv j none (some a) none) (some (w + 1)) none
        (fun r hr => by simp; omega)
  · unfold paceKey bph
    by_cases hwn : w < c.n
    · simp [hwn, show ¬ 1 + c.n ≤ w by omega, show ¬ 1 + c.n = w + 1 by omega]
    · simp [hwn, show ¬ 1 + c.n ≤ w by omega, show 1 + c.n = w + 1 by omega]

/-- The marks after SELECT and `i` further passes (`b2.py` `invariant`,
`the Round-3 design note` §1 `I(m)` extended through PACE):
for `i ≤ j` both cursors on `i`; for `i = j + 1 + q` the `B†` on record
`j + 1` (from the first PACE pass on, i.e. `q ≥ 1`) and the walker on record
`i` while `i ≤ n`. -/
def stage (lv : ℕ × Fin 4) (j n i : ℕ) : Marks :=
  if i ≤ j then cursorMarks lv j (some i) none (some i)
  else cursorMarks lv j (if i ≤ n then some i else none)
    (if i = j + 1 then none else some (j + 1)) none

/-- The key exposed after SELECT and `i` further passes. -/
def stageKey (j n i : ℕ) : Key :=
  if i ≤ j then Key.ALIGN else if i ≤ n then Key.PACE else Key.OUT

/-- The control after SELECT: run the pass the key names; `OUT` and every other
key stop this phase. -/
def postSelectStep : List Sym × Key → List Sym × Key
  | (w, Key.ALIGN) => alignPass w
  | (w, Key.PACE) => pacePass w
  | x => x

/-- **The cursor invariant `I(i)`** for every `i ≤ n + 1`: after SELECT (which
leaves `stage 0` and key `ALIGN`) and `i` post-SELECT passes, the word is
`render c (stage … i)` with key `stageKey … i`.  For every `n ≥ 1`, every
LIVE segment `(p, s)` of a real record and every selected ordinal `j < n`. -/
theorem cursor_invariant (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) :
    ∀ i, i ≤ c.n + 1 →
      postSelectStep^[i] (render c (stage (p, s) j c.n 0), Key.ALIGN) =
        (render c (stage (p, s) j c.n i), stageKey j c.n i) := by
  intro i
  induction i with
  | zero => intro _; simp [stageKey]
  | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      rcases lt_trichotomy i j with h | h | h
      · simp only [stage, stageKey, if_pos h.le, postSelectStep]
        rw [align_one_pass_nonfound c hwf p hp1 hpn s i j h hj]
        simp [show i + 1 ≤ j by omega]
      · subst h
        simp only [stage, stageKey, le_refl, if_true, postSelectStep]
        rw [align_one_pass_found c hwf p hp1 hpn s i hj]
        simp [show i + 1 ≤ c.n by omega]
      · have hin : i ≤ c.n := by omega
        simp only [stage, stageKey, if_neg (show ¬ i ≤ j by omega), if_pos hin,
          postSelectStep]
        rw [pace_one_pass c (p, s) j (j + 1) i (by omega) hin]
        simp only [if_neg (show ¬ i + 1 ≤ j by omega), if_neg (show ¬ i + 1 = j + 1 by omega)]
        by_cases hn : i < c.n
        · simp [hn, show i + 1 ≤ c.n by omega]
        · simp [hn, show ¬ i + 1 ≤ c.n by omega]

/-- The chain index of relative turn `k`: `CB = CB_0 CB_1 CB_3`. -/
def chainIdx : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Stage counters per chain (ROUND3 §1.6: `c_{k,1..5}`). -/
def stagesPerChain : ℕ := 5

/-- The ordinal, among the `S` of `CB`, of the first `S` of `CB_k`: under the
pre-counter ABI the `S` before `c_{k,1}` (`make_step_lift1`'s `target`, which
counts from 1: `5·idx(k) + 1`). -/
def sTarget (k : ℕ) : ℕ := stagesPerChain * chainIdx k

/-- The segment index written `LIVE` by the driver for winner side `d` on a
copy carrying relative turn `k` (`b2.py:135`). -/
def turnSeg (d : Fin 4) (k : ℕ) : ℕ := (k + (4 - d.val)) % 4

/-- `turnSeg` as a segment. -/
def outSide (d : Fin 4) (k : ℕ) : Fin 4 := ⟨turnSeg d k, Nat.mod_lt _ (by norm_num)⟩

/-- The state of an OUT pass: digit value read, inside the `B†` record,
segment counter, inside the target segment, a takeable flag seen there. -/
structure OState where
  dig : ℕ
  insel : Bool
  seg : ℕ
  tgt : Bool
  ok : Bool

/-- One symbol of an OUT pass for winner side `d` (`b2.py:126-146`); every `S`
is written unstarred (R4 X-5). -/
def outStep (d : Fin 4) (q : OState) : Sym → Sym × OState
  | Sym.D x => (Sym.D x, ⟨2 * q.dig + (if x then 1 else 0), q.insel, q.seg, q.tgt, q.ok⟩)
  | Sym.S _ => (Sym.S false, q)
  | Sym.B _ dag => (Sym.B false false, ⟨q.dig, dag, 0, false, q.ok⟩)
  | Sym.SEG _ => (Sym.SEG (q.insel && decide (q.seg = turnSeg d q.dig)),
      ⟨q.dig, q.insel, q.seg + 1, q.insel && decide (q.seg = turnSeg d q.dig), q.ok⟩)
  | Sym.flag m _ _ => (Sym.flag m false false,
      ⟨q.dig, q.insel, q.seg, q.tgt, q.ok || (q.tgt && decide (m ≠ Mark.n))⟩)
  | s => (s, q)

/-- The key of OUT: `LIFT` when the new LIVE segment has a takeable flag,
`HALT` (no receiver; the chain is dead) otherwise. -/
def outKey (q : OState) : Key := if q.ok then Key.LIFT else Key.HALT

/-- One OUT pass of the driver for winner side `d`. -/
def outPass (d : Fin 4) (w : List Sym) : List Sym × Key :=
  ((scan (outStep d) ⟨0, false, 0, false, false⟩ w).1,
    outKey (scan (outStep d) ⟨0, false, 0, false, false⟩ w).2)

/-- The marks OUT writes: `LIVE` on segment `turnSeg d k` of record `a`,
nothing else (in particular no `S*`, R4 X-5). -/
def outMarks (d : Fin 4) (c : Content) (a : ℕ) : Marks :=
  ⟨none, none, none, some (a, outSide d (digVal c.dig)), none, none⟩

/-- OUT's marks with the digit value `K` left general. -/
def outMarksK (d : Fin 4) (K a : ℕ) : Marks :=
  ⟨none, none, none, some (a, outSide d K), none, none⟩

/-- PFX's rewrite of one symbol of the working row: `a := b` in every counter,
`S*`, `B*`, `B†`, EM, T cleared; `LIVE` and `D` kept. -/
def pfxSym : Sym → Sym
  | Sym.cnt b _ => Sym.cnt b b
  | Sym.S _ => Sym.S false
  | Sym.B _ _ => Sym.B false false
  | Sym.flag m _ _ => Sym.flag m false false
  | s => s

/-- The working row PFX (`Q6SER`, R4-2) writes (ROUND3 6.3 (a)); the probe
word it also writes is not part of `R`. -/
def pfxPass (w : List Sym) : List Sym := w.map pfxSym

/-- The content after `a := b` on every counter: the working copies are reset
to the pristine ones (R4 X-2: this is a real rewrite, not the identity, since
TRAVEL has decremented the working digits). -/
def Content.restore (c : Content) : Content :=
  { c with cb := c.cb.map (List.map fun x => (x.1, x.1)) }

/-- The marks PFX leaves: only `LIVE`. -/
def pfxMarks (mk : Marks) : Marks := ⟨none, none, none, mk.live, none, none⟩

/-- A pass that may reject its input (SELECT with an illegal schedule). -/
def scanO {σ : Type} (f : σ → Sym → Option (Sym × σ)) : σ → List Sym → Option (List Sym × σ)
  | q, [] => some ([], q)
  | q, s :: l => (f q s).bind fun r => (scanO f r.2 l).map fun t => (r.1 :: t.1, t.2)

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

/-- The state of a SELECT pass: `B0` seen, in the LIVE segment, next flag is the
segment's first, ordinal of the next LIVE flag, what has been taken. -/
structure SState where
  b0 : Bool
  live : Bool
  first : Bool
  ord : ℕ
  taken : Option ℕ

/-- SELECT at one LIVE flag of mark `m` and ordinal `i`, under the scheduled act:
the new `taken` and the T bit written, or `none` if the act is illegal.  This is
`Tile.Construction.Encoding.SelectionAutomaton.stepMark` on ordinals (compare `selMark_eq_stepMark`
in `Tile.Construction.Select.CarriedWordSelection`). -/
def selMark : Option ℕ → ℕ → Mark → Act → Option (Option ℕ × Bool)
  | some k, _, _, Act.skip => some (some k, false)
  | some _, _, _, Act.take => none
  | none, _, Mark.y, Act.skip => some (none, false)
  | none, i, Mark.y, Act.take => some (some i, true)
  | none, _, Mark.f, Act.skip => none
  | none, i, Mark.f, Act.take => some (some i, true)
  | none, _, Mark.n, Act.skip => some (none, false)
  | none, _, Mark.n, Act.take => none

/-- One symbol of a SELECT pass (`b2.py:41-66`, the choice resolved by `acts`). -/
def selectStep (acts : ℕ → Act) (q : SState) : Sym → Option (Sym × SState)
  | Sym.B star dag =>
      some (Sym.B (if q.b0 then star else true) dag, ⟨true, false, false, q.ord, q.taken⟩)
  | Sym.SEG l => some (Sym.SEG l, ⟨q.b0, l, l, 0, q.taken⟩)
  | Sym.flag m e t =>
      if q.live then
        (selMark q.taken q.ord m (acts q.ord)).map fun r =>
          (Sym.flag m q.first r.2, ⟨q.b0, q.live, false, q.ord + 1, r.1⟩)
      else some (Sym.flag m e t, q)
  | s => some (s, q)

/-- SELECT's key: `ALIGN` if something was taken, else `HALT`. -/
def selectKey (q : SState) : Key := if q.taken.isSome then Key.ALIGN else Key.HALT

/-- One SELECT pass under the schedule `acts`. -/
def selectPass (acts : ℕ → Act) (w : List Sym) : Option (List Sym × Key) :=
  (scanO (selectStep acts) ⟨false, false, false, 0, none⟩ w).map fun r => (r.1, selectKey r.2)

/-- The Figure-13 selection run over a list of marks, ordinals from `i`: the
selected ordinal (or `none`), or `none` overall if the schedule is illegal. -/
def selRun (acts : ℕ → Act) : ℕ → Option ℕ → List Mark → Option (Option ℕ)
  | _, tk, [] => some tk
  | i, tk, m :: ms => (selMark tk i m (acts i)).bind fun r => selRun acts (i + 1) r.1 ms

/-- The working row SELECT reads: only `LIVE` (PFX's output marks). -/
def selInMarks (lv : ℕ × Fin 4) : Marks := ⟨none, none, none, some lv, none, none⟩

/-- SELECT's output marks: `B*` on `B0`, EM on ordinal 0, T on the taken
ordinal. -/
def selOutMarks (lv : ℕ × Fin 4) (r : Option ℕ) : Marks :=
  ⟨none, some 0, none, some lv, some 0, r⟩

/-- The SELECT state after `k` records without the LIVE segment. -/
def deadEnd (q : SState) (k : ℕ) : SState :=
  if k = 0 then q else ⟨true, false, false, 0, q.taken⟩

end Tile.Construction.Passes.Out.CarriedWord


