-- Prove2me | Definitions.hex_c0.hex_9b.Def_Tile_Construction_Select_Align
-- name    : Tile_Construction_Select_Align
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:14.540118+00:00
-- url     : https://prove2.me/theorems/c09ba91c-733c-4399-986e-20d952f4bc73
-- title:
--   Tile.Construction.Select.Align
-- statement:
--   The physical ALIGN pass computes `Tile.Construction.Passes.Out.CarriedWord.alignPass` on the whole.
--
--   Definition layer of module `Tile.Construction.Select.Align` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Align.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a8.hex_77.Def_Tile_Construction_Select_Certificate
import Definitions.hex_2d.hex_02.Def_Tile_Construction_Select_Codes_grp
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

deriving instance DecidableEq for Tile.Construction.Passes.Out.CarriedWord.AState

deriving instance DecidableEq for Tile.Construction.Passes.Out.CarriedWord.PState

/-- A starred record header `B*`. -/
def isBstar : Sym → Bool
  | Sym.B true _ => true
  | _ => false

/-- A flag carrying EM. -/
def isEM : Sym → Bool
  | Sym.flag _ true _ => true
  | _ => false

theorem countP_plain (p : Sym → Bool) (hp : ∀ s, Plain s → p s = false) (l : List Sym)
    (hl : ∀ x ∈ l, Plain x) : l.countP p = 0 :=
  List.countP_eq_zero.mpr fun x hx => by simp [hp x (hl x hx)]

theorem countP_inSeg (p : Sym → Bool) (hp : ∀ s, InSeg s → p s = false) (l : List Sym)
    (hl : ∀ x ∈ l, InSeg x) : l.countP p = 0 :=
  List.countP_eq_zero.mpr fun x hx => by simp [hp x (hl x hx)]

theorem isBstar_plain (s : Sym) (h : Plain s) : isBstar s = false := by
  cases s <;> simp_all [Plain, isBstar]

theorem isEM_plain (s : Sym) (h : Plain s) : isEM s = false := by
  cases s <;> simp_all [Plain, isEM]

theorem isBstar_inSeg (s : Sym) (h : InSeg s) : isBstar s = false := by
  cases s <;> simp_all [InSeg, isBstar]

theorem countP_Bstar_recSyms (c : Content) (mk : Marks) (r : ℕ) :
    (recSyms c mk r).countP isBstar = if mk.bstar = some r then 1 else 0 := by
  simp only [recSyms, List.countP_cons]
  rw [countP_inSeg isBstar isBstar_inSeg _ (inSeg_segsOf c _ _ _ r)]
  by_cases h : mk.bstar = some r <;> simp [h, isBstar]

/-- At most one `B*` among records `r, …, r+k-1`, and none if `B*` is before `r`. -/
theorem countP_Bstar_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).countP isBstar ≤ 1 ∧
      ((∀ x, mk.bstar = some x → x < r) → (recsFrom c mk r k).countP isBstar = 0)
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      obtain ⟨ih1, ih2⟩ := countP_Bstar_recsFrom c mk k (r + 1)
      simp only [recsFrom, List.countP_append, countP_Bstar_recSyms]
      refine ⟨?_, fun hall => ?_⟩
      · by_cases h : mk.bstar = some r
        · have := ih2 (fun x hx => by rw [h] at hx; cases hx; omega)
          simp [h, this]
        · simp only [h, if_false]; omega
      · have h : mk.bstar ≠ some r := fun h => absurd (hall r h) (lt_irrefl r)
        have := ih2 (fun x hx => Nat.lt_succ_of_lt (hall x hx))
        simp [h, this]

/-- **A rendered word has at most one `B*`.** -/
theorem render_countP_Bstar (c : Content) (mk : Marks) : (render c mk).countP isBstar ≤ 1 := by
  obtain ⟨h1, h2⟩ := countP_Bstar_recsFrom c mk c.n 1
  simp only [render, List.countP_append, List.countP_cons,
    countP_plain isBstar isBstar_plain _ (plain_preSyms c mk),
    countP_plain isBstar isBstar_plain _ (plain_postSyms c)]
  by_cases h : mk.bstar = some 0
  · have := h2 (fun x hx => by rw [h] at hx; cases hx; omega)
    simp [h, this, isBstar]
  · have hb : isBstar (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) = false := by
      simp [h, isBstar]
    rw [hb]; simp only [Bool.false_eq_true, if_false]; omega

/-- At most one EM flag in a flag list, and none if the list is not LIVE or EM
is before its first ordinal. -/
theorem countP_EM_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).countP isEM ≤ 1 ∧
      ((L = false ∨ ∀ x, em = some x → x < i) → (flagSyms L em t i ms).countP isEM = 0)
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      obtain ⟨ih1, ih2⟩ := countP_EM_flagSyms L em t (i + 1) ms
      simp only [flagSyms, List.countP_cons]
      refine ⟨?_, fun hc => ?_⟩
      · by_cases h : (L && decide (em = some i)) = true
        · have hL : L = true ∧ em = some i := by simpa using h
          have := ih2 (Or.inr fun x hx => by rw [hL.2] at hx; cases hx; omega)
          rw [h, this]
          simp [isEM]
        · have : isEM (Sym.flag m (L && decide (em = some i)) (L && decide (t = some i))) =
            false := by
            simp only [Bool.not_eq_true] at h; simp [isEM, h]
          rw [this]; simp only [Bool.false_eq_true, if_false]; omega
      · have hh : (L && decide (em = some i)) = false := by
          rcases hc with hL | hall
          · simp [hL]
          · have : em ≠ some i := fun h => absurd (hall i h) (lt_irrefl i)
            simp [this]
        have := ih2 (hc.imp id fun hall x hx => Nat.lt_succ_of_lt (hall x hx))
        simp [isEM, hh, this]

theorem countP_EM_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) :
    (segSyms c live em t r s).countP isEM ≤ if live = some (r, s) then 1 else 0 := by
  obtain ⟨h1, h2⟩ := countP_EM_flagSyms (decide (live = some (r, s))) em t 0 (c.tab r s)
  rw [segSyms, List.countP_cons]
  have hseg : isEM (Sym.SEG (decide (live = some (r, s)))) = false := rfl
  rw [hseg]
  simp only [Bool.false_eq_true, if_false, Nat.add_zero]
  by_cases h : live = some (r, s)
  · rw [if_pos h]; exact h1
  · rw [if_neg h]
    exact (h2 (Or.inl (decide_eq_false h))).le

/-- At most one of the four segments of a record is LIVE. -/
theorem live_ind_sum (live : Option (ℕ × Fin 4)) (r : ℕ) :
    (if live = some (r, 0) then 1 else 0) + (if live = some (r, 1) then 1 else 0) +
      (if live = some (r, 2) then 1 else 0) + (if live = some (r, 3) then 1 else 0) ≤ 1 := by
  rcases live with _ | ⟨r', s'⟩
  · simp
  · by_cases hr : r' = r
    · subst hr
      fin_cases s' <;> simp
    · simp [hr]

theorem countP_EM_segsOf (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ) :
    (segsOf c live em t r).countP isEM ≤ 1 ∧
      ((∀ s, live ≠ some (r, s)) → (segsOf c live em t r).countP isEM = 0) := by
  have h0 := countP_EM_segSyms c live em t r 0
  have h1 := countP_EM_segSyms c live em t r 1
  have h2 := countP_EM_segSyms c live em t r 2
  have h3 := countP_EM_segSyms c live em t r 3
  simp only [segsOf, List.countP_append]
  refine ⟨?_, fun hall => ?_⟩
  · have hs := live_ind_sum live r
    generalize (if live = some (r, 0) then 1 else 0) = a0 at h0 hs
    generalize (if live = some (r, 1) then 1 else 0) = a1 at h1 hs
    generalize (if live = some (r, 2) then 1 else 0) = a2 at h2 hs
    generalize (if live = some (r, 3) then 1 else 0) = a3 at h3 hs
    omega
  · rw [if_neg (hall 0)] at h0
    rw [if_neg (hall 1)] at h1
    rw [if_neg (hall 2)] at h2
    rw [if_neg (hall 3)] at h3
    omega

/-- At most one EM flag among records `r, …, r+k-1`, and none if LIVE is
before `r`. -/
theorem countP_EM_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).countP isEM ≤ 1 ∧
      ((∀ x s, mk.live = some (x, s) → x < r) → (recsFrom c mk r k).countP isEM = 0)
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      obtain ⟨ih1, ih2⟩ := countP_EM_recsFrom c mk k (r + 1)
      obtain ⟨g1, g2⟩ := countP_EM_segsOf c mk.live mk.em mk.t r
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons, isEM,
        Bool.false_eq_true, if_false, Nat.add_zero]
      refine ⟨?_, fun hall => ?_⟩
      · by_cases h : ∃ s, mk.live = some (r, s)
        · obtain ⟨s, hs⟩ := h
          have := ih2 (fun x s' hx => by rw [hs] at hx; cases hx; omega)
          omega
        · have := g2 (fun s hs => h ⟨s, hs⟩)
          omega
      · have := g2 (fun s hs => absurd (hall r s hs) (lt_irrefl r))
        have := ih2 (fun x s hx => Nat.lt_succ_of_lt (hall x s hx))
        omega

/-- **A rendered word has at most one EM flag.** -/
theorem render_countP_EM (c : Content) (mk : Marks) : (render c mk).countP isEM ≤ 1 := by
  obtain ⟨h1, -⟩ := countP_EM_recsFrom c mk c.n 1
  simp only [render, List.countP_append, List.countP_cons, isEM, Bool.false_eq_true, if_false,
    Nat.add_zero, countP_plain isEM isEM_plain _ (plain_preSyms c mk),
    countP_plain isEM isEM_plain _ (plain_postSyms c)]
  omega

/-- Every symbol of a carried word without `S*` and `B†` is in the ALIGN
alphabet. -/
theorem rowF_align (c : Content) (mk : Marks) (hs : mk.sstar = none) (hdag : mk.bdag = none) :
    ∀ x ∈ rowF c mk, x ∈ alignAlphabet := by
  apply rowF_mem alignAlphabet c mk hs
  · intro x; cases x <;> simp [alignAlphabet]
  · intro x hx; simp [alignAlphabet, hx]
  · intro st r; rw [hdag]; cases st <;> simp [alignAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [alignAlphabet]
    | flag m e t => simp [alignAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

theorem alignStep_bst (q : AState) (s : Sym) (h : (alignStep q s).2.bst ≠ 0) :
    q.bst ≠ 0 ∨ isBstar s = true := by
  cases s with
  | B st dg =>
      cases st
      · simp only [alignStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1
        · left; omega
        · exact Or.inl h
      · exact Or.inr rfl
  | flag m e t =>
      simp only [alignStep] at h
      split_ifs at h <;> exact Or.inl h
  | SEG l => exact Or.inl h
  | _ => exact Or.inl h

theorem alignStep_em (q : AState) (s : Sym) (h : (alignStep q s).2.em ≠ 0) :
    q.em ≠ 0 ∨ isEM s = true := by
  cases s with
  | B st dg =>
      simp only [alignStep] at h
      split_ifs at h <;> exact Or.inl h
  | flag m e t =>
      cases e
      · simp only [alignStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1 h2
        · left; omega
        · exact Or.inl h
        · exact Or.inl h
      · exact Or.inr rfl
  | SEG l => exact Or.inl h
  | _ => exact Or.inl h

/-- **Few cursors make an admissible ALIGN run.** -/
theorem admRun_align : ∀ (w : List Sym) (q : AState),
    (q.bst ≠ 0 → w.countP isBstar = 0) → (q.em ≠ 0 → w.countP isEM = 0) →
      w.countP isBstar ≤ 1 → w.countP isEM ≤ 1 → AdmRun alignStep alignAdm q w
  | [], _ => fun _ _ _ _ => trivial
  | s :: w, q => by
      intro hb he cb ce
      simp only [List.countP_cons] at hb he cb ce
      refine ⟨?_, admRun_align w _ ?_ ?_ (by split at cb <;> omega) (by split at ce <;> omega)⟩
      · cases s with
        | B st dg =>
            cases st
            · rfl
            · by_contra hq
              have : q.bst ≠ 0 := by simpa [alignAdm] using hq
              have := hb this
              simp [isBstar] at this
        | flag m e t =>
            cases e
            · rfl
            · by_contra hq
              have hq' : q.live = true ∧ q.em ≠ 0 := by simpa [alignAdm] using hq
              have := he hq'.2
              simp [isEM] at this
        | _ => rfl
      · intro h
        rcases alignStep_bst q s h with h1 | h1
        · have := hb h1; split at this <;> omega
        · rw [h1, if_pos rfl] at cb; omega
      · intro h
        rcases alignStep_em q s h with h1 | h1
        · have := he h1; split at this <;> omega
        · rw [h1, if_pos rfl] at ce; omega

theorem countP_rowF (p : Sym → Bool) (hE : p Sym.E = false) (c : Content) (mk : Marks) :
    (rowF c mk).countP p = (render c mk).countP p := by
  rw [render_eq_rowF, List.countP_append]; simp [hE]

/-- **Every carried word is an admissible ALIGN run.** -/
theorem admRun_rowF_align (c : Content) (mk : Marks) :
    AdmRun alignStep alignAdm aq0 (rowF c mk) := by
  apply admRun_align _ aq0 (fun h => absurd rfl h) (fun h => absurd rfl h)
  · rw [countP_rowF isBstar rfl]; exact render_countP_Bstar c mk
  · rw [countP_rowF isEM rfl]; exact render_countP_EM c mk

namespace BF

/-- The ALIGN code table with (phase, `AState`) keys. -/
def alignCodeS : List ((Ph × AState) × ℕ) :=
  alignCode.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2⟩), x.2.2)

/-- The reset-key id of a word-level key with a receiver (R5: PACE's `OUT` is
the physical key `FUP`). -/
def kid : Key → Option ℕ
  | Key.ALIGN => some keyALIGN
  | Key.PACE => some keyPACE
  | Key.OUT => some keyFUP
  | _ => none

theorem align_endCheck : data.endScanCheckB (keyG alignKey) kid alignCodeS = true := by
  rw [← Data.endScanCheckB_eq_tree data treeOK]
  decide +kernel

theorem align_headerCheck : data.headerScanCheckB alignCodeS alignStart (ph0, aq0) = true := by
  decide +kernel

theorem align_start : alignStart < data.n := by decide +kernel

theorem kid_live (k : Key) (j : ℕ) (hj : kid k = some j) : j ∈ data.liveKeys := by
  have hl : data.liveKeys = [keyALIGN, keyFUP, keyPACE, keyBterm] :=
    show [keyALIGN, keyFUP, keyPACE, keyBterm] = [keyALIGN, keyFUP, keyPACE, keyBterm] from rfl
  rw [hl]
  cases k <;> simp only [kid, Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;> simp

/-- The stage words of the ALIGN/PACE phase carry no `S*`. -/
theorem stage_sstar (lv : ℕ × Fin 4) (j n i : ℕ) : (stage lv j n i).sstar = none := by
  unfold stage; split_ifs <;> rfl

/-- The stage words of the ALIGN part carry no `B†`. -/
theorem stage_bdag_align (lv : ℕ × Fin 4) (j n i : ℕ) (hi : i ≤ j) :
    (stage lv j n i).bdag = none := by
  simp [stage, hi, cursorMarks]

/-- One step of the cursor invariant: the post-SELECT pass `i` maps stage `i`
to stage `i + 1`. -/
theorem stage_step (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    postSelectStep (render c (stage (p, s) j c.n i), stageKey j c.n i) =
      (render c (stage (p, s) j c.n (i + 1)), stageKey j c.n (i + 1)) := by
  have h1 := cursor_invariant c hwf p hp1 hpn s j hj i (by omega)
  have h2 := cursor_invariant c hwf p hp1 hpn s j hj (i + 1) (by omega)
  rw [Function.iterate_succ_apply', h1] at h2
  exact h2

end BF

end Tile.Construction.Select.Select


