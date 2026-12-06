-- Prove2me | Definitions.hex_82.hex_f8.Def_Tile_Construction_Select_Fast
-- name    : Tile_Construction_Select_Fast
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:08.045166+00:00
-- url     : https://prove2.me/theorems/82f80dde-c3b6-4dbc-9b75-0be638e0652f
-- title:
--   Tile.Construction.Select.Fast
-- statement:
--   Logarithmic table lookups for the BF scan checks.
--
--   Definition layer of module `Tile.Construction.Select.Fast` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Fast.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6c.hex_0a.Def_Tile_Checker_IndexTree
import Definitions.hex_45.hex_54.Def_Tile_Construction_Select_Fits_grp
import Definitions.hex_bc.hex_d4.Def_Tile_Checker_TreeStockFast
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

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Checker.IndexTree

theorem zipRecs_drop_two (os : List (List (Bool × ℕ))) (m : ℕ) :
    (os.drop 2).getD m [] = os.getD (m + 2) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

/-- A state's record: its key and its options on bits `0` and `1`. -/
abbrev Rec := ℕ × List (Bool × ℕ) × List (Bool × ℕ)

/-- The records of states `0, 1, …`, read off `keyTable` and `optTable` in one pass. -/
def zipRecs : List ℕ → List (List (Bool × ℕ)) → List Rec
  | [], _ => []
  | k :: ks, os => (k, os.getD 0 [], os.getD 1 []) :: zipRecs ks (os.drop 2)

theorem zipRecs_length : ∀ (ks : List ℕ) (os : List (List (Bool × ℕ))),
    (zipRecs ks os).length = ks.length
  | [], _ => rfl
  | _ :: ks, os => by simp [zipRecs, zipRecs_length ks]

theorem zipRecs_get : ∀ (ks : List ℕ) (os : List (List (Bool × ℕ))) (s : ℕ), s < ks.length →
    (zipRecs ks os)[s]? = some (ks.getD s 0, os.getD (2 * s) [], os.getD (2 * s + 1) [])
  | [], _, _, h => by simp at h
  | k :: ks, os, 0, _ => by simp [zipRecs]
  | k :: ks, os, s + 1, h => by
      simp only [zipRecs, List.getElem?_cons_succ, List.getD_cons_succ]
      rw [zipRecs_get ks (os.drop 2) s (by simpa using h), zipRecs_drop_two, zipRecs_drop_two,
          show 2 * s + 2 = 2 * (s + 1) by omega,
        show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega]

/-- A complete tree of depth `d` over the first `2^d - 1` elements, and the rest. -/
def build {α : Type} : ℕ → List α → T α × List α
  | 0, l => (.leaf, l)
  | d + 1, l =>
    match build d l with
    | (lt, []) => (lt, [])
    | (lt, v :: l2) =>
      match build d l2 with
      | (rt, l3) => (.node (lt.size + 1 + rt.size) lt v rt, l3)

theorem build_spec {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).1.toList ++ (build d l).2 = l ∧ (build d l).1.wfB = true
  | 0, l => ⟨rfl, rfl⟩
  | d + 1, l => by
      obtain ⟨h1, w1⟩ := build_spec d l
      unfold build
      split
      · rename_i lt heq
        rw [heq] at h1 w1
        simpa using And.intro h1 w1
      · rename_i lt v l2 heq
        rw [heq] at h1 w1
        obtain ⟨h2, w2⟩ := build_spec d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at h2 w2
        refine ⟨?_, ?_⟩
        · simp only [T.toList, List.append_assoc, List.cons_append, h2]
          exact h1
        · simp [T.wfB, w1, w2]

/-- The record tree of a table (depth `12`: up to `4095` states). -/
def recTree (D : Data) : T Rec := (build 12 (zipRecs D.keyTable D.optTable)).1

/-- The record of state `s` (the empty record past the end). -/
def recAt (t : T Rec) (s : ℕ) : Rec := (t.get? s).getD (0, [], [])

/-- The tree fits (`build` consumed everything) and `optTable` has two rows per state. -/
def TreeOK (D : Data) : Prop :=
  (build 12 (zipRecs D.keyTable D.optTable)).2 = [] ∧ D.optTable.length ≤ 2 * D.keyTable.length

instance (D : Data) : Decidable (TreeOK D) := by
  unfold TreeOK; infer_instance

theorem recAt_eq (D : Data) (h : TreeOK D) (s : ℕ) :
    recAt (recTree D) s = (D.keyOf s, D.opts s false, D.opts s true) := by
  obtain ⟨hrest, hlen⟩ := h
  obtain ⟨hl, hw⟩ := build_spec 12 (zipRecs D.keyTable D.optTable)
  rw [hrest, List.append_nil] at hl
  unfold recAt recTree
  rw [T.get?_eq _ hw, hl]
  unfold Data.keyOf Data.opts
  by_cases hs : s < D.keyTable.length
  · rw [zipRecs_get _ _ s hs]
    simp
  · rw [List.getElem?_eq_none (by rw [zipRecs_length]; omega)]
    simp only [Option.getD_none, Bool.toNat_false, Nat.add_zero, Bool.toNat_true]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]
    simp

/-- The key of state `s` in the tree. -/
def keyT (t : T Rec) (s : ℕ) : ℕ := (recAt t s).1

/-- The options of state `s` on bit `b` in the tree. -/
def optsT (t : T Rec) (s : ℕ) (b : Bool) : List (Bool × ℕ) :=
  if b then (recAt t s).2.2 else (recAt t s).2.1

theorem keyT_eq (D : Data) (h : TreeOK D) (s : ℕ) : keyT (recTree D) s = D.keyOf s := by
  unfold keyT
  rw [recAt_eq D h]

theorem optsT_eq (D : Data) (h : TreeOK D) (s : ℕ) (b : Bool) :
    optsT (recTree D) s b = D.opts s b := by
  unfold optsT
  rw [recAt_eq D h]
  cases b <;> rfl

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT optsT keyT_eq optsT_eq build build_spec)

section Tree

variable (t : T Rec)

/-- `Data.pick` with the options read from the tree. -/
def pickT (s : ℕ) (b a : Bool) : Bool × ℕ :=
  if a = true ∧ (optsT t s b).length = 2 then (optsT t s b).getD 1 (false, 0)
  else (optsT t s b).getD 0 (false, 0)

/-- `Data.tableScan` with the options read from the tree. -/
def tableScanT : ℕ → List (Bool × Bool) → ℕ × List Bool
  | s, [] => (s, [])
  | s, σ :: w => ((tableScanT (pickT t s σ.1 σ.2).2 w).1,
      (pickT t s σ.1 σ.2).1 :: (tableScanT (pickT t s σ.1 σ.2).2 w).2)

/-- `Data.endScanCheckB` over the tree; `ok` is the key test (`Data.keyOK D kid`). -/
def endScanCheckT {σ : Type} (ok : Key → ℕ → Bool) (key : σ → Key) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => (tableScanT t x.2 (symBitsF Sym.E)).2 == encF Sym.E &&
    ok (key x.1) (keyT t (tableScanT t x.2 (symBitsF Sym.E)).1)

end Tree

namespace Data

variable (D : Data) (h : TreeOK D)

include h

theorem pickT_eq (s : ℕ) (b a : Bool) : pickT (recTree D) s b a = D.pick s b a := by
  simp only [pickT, Data.pick, optsT_eq D h]

theorem tableScanT_eq : ∀ (s : ℕ) (w : List (Bool × Bool)),
    tableScanT (recTree D) s w = D.tableScan s w
  | _, [] => rfl
  | s, x :: w => by
      have ih : ∀ s', tableScanT (recTree D) s' w = D.tableScan s' w :=
        fun s' => tableScanT_eq s' w
      simp only [tableScanT, Data.tableScan, pickT_eq D h, ih]

theorem tableScan_eq_tree : tableScanT (recTree D) = D.tableScan :=
  funext fun s => funext fun w => tableScanT_eq D h s w

/-- **The end check is its tree form.** -/
theorem endScanCheckB_eq_tree {σ : Type} [DecidableEq σ] (key : σ → Key) (kid : Key → Option ℕ)
    (ct : List (σ × ℕ)) :
    endScanCheckT (recTree D) (D.keyOK kid) key ct = D.endScanCheckB key kid ct := by
  have hk : keyT (recTree D) = D.keyOf := funext (keyT_eq D h)
  unfold endScanCheckT
  rw [tableScan_eq_tree D h, hk]
  all_goals rfl

end Data

/-- One mixed-radix digit: `a` shifted by the radix `r`, plus `b`. -/
def digitMR (r a b : ℕ) : ℕ := a * r + b

theorem digitMR_inj {r a b a' b' : ℕ} (hb : b < r) (hb' : b' < r)
    (h : digitMR r a b = digitMR r a' b') :
    a = a' ∧ b = b' := by
  unfold digitMR at h
  have hr : 0 < r := by omega
  have h1 : (a * r + b) / r = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * r + b') / r = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha
  exact ⟨rfl, by omega⟩

/-- A code of keys by natural numbers, injective on the keys `ok` accepts. -/
structure KeyCode (σ : Type) where
  code : σ → ℕ
  ok : σ → Bool
  inj : ∀ a b, ok a = true → ok b = true → code a = code b → a = b

section Codes

variable {σ : Type}

/-- Binary search for the code `k` in a tree listing keys with increasing codes. -/
def codeSearch (K : KeyCode σ) (k : ℕ) : T (σ × ℕ) → Option ℕ
  | .leaf => none
  | .node _ l v r =>
      if k < K.code v.1 then codeSearch K k l
      else if k = K.code v.1 then some v.2 else codeSearch K k r

/-- The code of a key by binary search (`none` for a key outside the code's range). -/
def codeLookup (K : KeyCode σ) (t : T (σ × ℕ)) (q : σ) : Option ℕ :=
  if K.ok q then codeSearch K (K.code q) t else none

/-- Strictly increasing. -/
def codesSortedB : List ℕ → Bool
  | a :: b :: l => decide (a < b) && codesSortedB (b :: l)
  | _ => true

/-- A code table fit for binary search: every key accepted, codes strictly
increasing, and `build 10` lists all of it. -/
def codesOK (K : KeyCode σ) (ct : List (σ × ℕ)) : Bool :=
  ct.all (fun x => K.ok x.1) && codesSortedB (ct.map fun x => K.code x.1) && (build 10 ct).2.isEmpty

/-- The search tree of a code table. -/
def codeTree (ct : List (σ × ℕ)) : T (σ × ℕ) := (build 10 ct).1

end Codes

theorem boolToNat_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem boolToNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A flag as the last digit: equal codes give equal digits. -/
theorem digitMR_toNat_inj {a a' : ℕ} {b b' : Bool}
    (h : digitMR 2 a b.toNat = digitMR 2 a' b'.toNat) :
    a = a' ∧ b = b' :=
  let h' := digitMR_inj (boolToNat_lt_two b) (boolToNat_lt_two b') h
  ⟨h'.1, boolToNat_inj h'.2⟩

/-- The code of a grammar phase `(tag, field, seen)`: field below `32`. -/
def phCode (p : Ph) : ℕ := digitMR 2 (digitMR 32 p.1 p.2.1) p.2.2.toNat

theorem phCode_inj {p p' : Ph} (hp : p.2.1 < 32) (hp' : p'.2.1 < 32) (h : phCode p = phCode p') :
    p = p' := by
  obtain ⟨h1, h2⟩ := digitMR_toNat_inj h
  obtain ⟨h3, h4⟩ := digitMR_inj hp hp' h1
  exact Prod.ext h3 (Prod.ext h4 h2)

/-- The code of an ALIGN state (cursors below `32`), below `2048`. -/
def aStateCode (q : AState) : ℕ := digitMR 2 (digitMR 32 q.bst q.em) q.live.toNat

theorem aStateCode_lt (q : AState) (h : q.bst < 32 ∧ q.em < 32) : aStateCode q < 2048 := by
  have := boolToNat_lt_two q.live
  unfold aStateCode digitMR
  omega

theorem aStateCode_inj {q q' : AState} (hq : q.em < 32) (hq' : q'.em < 32)
    (h : aStateCode q = aStateCode q') :
    q = q' := by
  obtain ⟨h1, h2⟩ := digitMR_toNat_inj h
  obtain ⟨h3, h4⟩ := digitMR_inj hq hq' h1
  cases q; cases q'
  simp_all

/-- **The key code of the ALIGN codes** `(phase, AState)`. -/
def alignKeyCode : KeyCode (Ph × AState) where
  code g := digitMR 2048 (phCode g.1) (aStateCode g.2)
  ok g := decide (g.1.2.1 < 32) && decide (g.2.bst < 32) && decide (g.2.em < 32)
  inj a b ha hb h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
    obtain ⟨h1, h2⟩ := digitMR_inj (aStateCode_lt _ ⟨ha.1.2, ha.2⟩) (aStateCode_lt _ ⟨hb.1.2, hb.2⟩)
        h
    exact Prod.ext (phCode_inj ha.1.1 hb.1.1 h1) (aStateCode_inj ha.2 hb.2 h2)

/-- The code of a PACE state (`wk` below `32`), below `64`. -/
def pStateCode (q : PState) : ℕ := digitMR 32 q.ds.toNat q.wk

theorem pStateCode_lt (q : PState) (h : q.wk < 32) : pStateCode q < 64 := by
  have := boolToNat_lt_two q.ds
  unfold pStateCode digitMR
  omega

theorem pStateCode_inj {q q' : PState} (hq : q.wk < 32) (hq' : q'.wk < 32)
    (h : pStateCode q = pStateCode q') :
    q = q' := by
  obtain ⟨h1, h2⟩ := digitMR_inj hq hq' h
  have h3 := boolToNat_inj h1
  cases q; cases q'
  simp_all

/-- **The key code of the PACE codes** `(phase, PState)`. -/
def paceKeyCode : KeyCode (Ph × PState) where
  code g := digitMR 64 (phCode g.1) (pStateCode g.2)
  ok g := decide (g.1.2.1 < 32) && decide (g.2.wk < 32)
  inj a b ha hb h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
    obtain ⟨h1, h2⟩ := digitMR_inj (pStateCode_lt _ ha.2) (pStateCode_lt _ hb.2) h
    exact Prod.ext (phCode_inj ha.1 hb.1 h1) (pStateCode_inj ha.2 hb.2 h2)

/-- The code of a finite OUT state `(digit count, OState)` (numbers below `32`),
below `262144`. -/
def oStateCode (g : ℕ × OState) : ℕ :=
  digitMR 2 (digitMR 2 (digitMR 32 (digitMR 2 (digitMR 32 g.1 g.2.dig) g.2.insel.toNat) g.2.seg)
      g.2.tgt.toNat) g.2.ok.toNat

def oStateOK (g : ℕ × OState) : Bool := decide (g.1 < 32) && decide (g.2.dig < 32) &&
    decide (g.2.seg < 32)

theorem oStateCode_lt (g : ℕ × OState) (h : oStateOK g = true) : oStateCode g < 262144 := by
  simp only [oStateOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have := boolToNat_lt_two g.2.insel
  have := boolToNat_lt_two g.2.tgt
  have := boolToNat_lt_two g.2.ok
  unfold oStateCode digitMR
  omega

theorem oStateCode_inj {g g' : ℕ × OState} (hg : oStateOK g = true) (hg' : oStateOK g' = true)
    (h : oStateCode g = oStateCode g') : g = g' := by
  simp only [oStateOK, Bool.and_eq_true, decide_eq_true_eq] at hg hg'
  obtain ⟨h1, h2⟩ := digitMR_toNat_inj h
  obtain ⟨h3, h4⟩ := digitMR_toNat_inj h1
  obtain ⟨h5, h6⟩ := digitMR_inj hg.2 hg'.2 h3
  obtain ⟨h7, h8⟩ := digitMR_toNat_inj h5
  obtain ⟨h9, h10⟩ := digitMR_inj hg.1.2 hg'.1.2 h7
  obtain ⟨n, ⟨dig, insel, seg, tgt, ok⟩⟩ := g
  obtain ⟨n', ⟨dig', insel', seg', tgt', ok'⟩⟩ := g'
  simp_all

/-- **The key code of the OUT codes** `(phase, (digit count, OState))`. -/
def outKeyCode : KeyCode (Ph × (ℕ × OState)) where
  code g := digitMR 262144 (phCode g.1) (oStateCode g.2)
  ok g := decide (g.1.2.1 < 32) && oStateOK g.2
  inj a b ha hb h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
    obtain ⟨h1, h2⟩ := digitMR_inj (oStateCode_lt _ ha.2) (oStateCode_lt _ hb.2) h
    exact Prod.ext (phCode_inj ha.1 hb.1 h1) (oStateCode_inj ha.2 hb.2 h2)

/-- The code of a SELECT signature, below `16`. -/
def sigCode (g : Bool × Bool × Bool × Bool) : ℕ :=
  digitMR 2 (digitMR 2 (digitMR 2 g.1.toNat g.2.1.toNat) g.2.2.1.toNat) g.2.2.2.toNat

theorem sigCode_lt (g : Bool × Bool × Bool × Bool) : sigCode g < 16 := by
  have := boolToNat_lt_two g.1
  have := boolToNat_lt_two g.2.1
  have := boolToNat_lt_two g.2.2.1
  have := boolToNat_lt_two g.2.2.2
  unfold sigCode digitMR
  omega

theorem sigCode_inj {g g' : Bool × Bool × Bool × Bool} (h : sigCode g = sigCode g') : g = g' := by
  obtain ⟨h1, h2⟩ := digitMR_toNat_inj h
  obtain ⟨h3, h4⟩ := digitMR_toNat_inj h1
  obtain ⟨h5, h6⟩ := digitMR_inj (boolToNat_lt_two _) (boolToNat_lt_two _) h3
  exact Prod.ext (boolToNat_inj h5) (Prod.ext (boolToNat_inj h6) (Prod.ext h4 h2))

/-- **The key code of the SELECT codes** `(phase, signature)`. -/
def selKeyCode : KeyCode (Ph × (Bool × Bool × Bool × Bool)) where
  code g := digitMR 16 (phCode g.1) (sigCode g.2)
  ok g := decide (g.1.2.1 < 32)
  inj a b ha hb h := by
    simp only [decide_eq_true_eq] at ha hb
    obtain ⟨h1, h2⟩ := digitMR_inj (sigCode_lt _) (sigCode_lt _) h
    exact Prod.ext (phCode_inj ha hb h1) (sigCode_inj h2)

section Fast

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- `Data.rowCheckB` with the table read from the record tree and the code found by binary
search. -/
def rowCheckF (t : T Rec) (K : KeyCode σ) (cT : T (σ × ℕ)) (x : σ × ℕ) : Bool :=
  alpha.all fun s => !adm x.1 s ||
    match codeLookup K cT (step x.1 s).2 with
    | none => false
    | some c' => tableScanT t x.2 (symBitsF s) == (c', encF (step x.1 s).1)

end Fast

section Cells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (tripleKey)

/-- `routeDirection` with cells compared as triples. -/
def routeDirectionF (current next : Position 3) : Direction 3 :=
  ((directions 3).find? fun d => decide (tripleKey (nbr current d) = tripleKey next)).getD xp

/-- `Data.geomB` with cells compared as triples. -/
def geomF (p : Position 3) : Bool :=
  decide (-1 ≤ p 0) && decide (p 0 ≤ 31) &&
  (!(decide (p 0 = -1)) || (decide (p 2 ≤ 2) && !(decide
      (tripleKey p = tripleKey (pos (-1) 1 0))))) &&
  (!(decide (p 0 = 31)) || decide (tripleKey p = tripleKey (pos 31 1 0)) || decide (6 ≤ p 2))

namespace Data

variable (D : Data)

/-- `othersB` with the occupied cells carried as triples. -/
def othersF (occ : List (ℤ × ℤ × ℤ)) (p : Position 3) (κ : Kind) (o : Direction 3) : Bool :=
  (directions 3).all fun d => decide (d = o) || decide (tripleKey (nbr p d) ∈ occ) || D.emptyB d κ

/-- `routeB` with the occupied cells carried as triples. -/
def routeF (b bp final : Bool) : List (ℤ × ℤ × ℤ) → List Slot → Bool
  | _, [] => false
  | occ, [x] =>
      let o := if final then yp else zp
      decide (tripleKey (nbr x.1 o) ∉ occ) &&
      (if final then D.exitHeadB x.2.1 else D.exitLUB x.2.1) &&
      D.othersF occ x.1 x.2.1 o
  | occ, x :: y :: rest =>
      let o := routeDirectionF x.1 y.1
      decide (tripleKey (nbr x.1 o) = tripleKey y.1) && decide (tripleKey y.1 ∉ occ) &&
      (match y.2.2 with
        | Mode.plain => D.uniqueB o x.2.1 y.2.1 || D.uniqueRowB b bp o x.2.1 y.2.1
        | Mode.choice => D.choiceB b o x.2.1) &&
      D.othersF occ x.1 x.2.1 o &&
      routeF b bp final (tripleKey x.1 :: occ) (y :: rest)

end Data

end Cells

end Tile.Construction.Select.Select


