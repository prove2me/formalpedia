-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF.out_scanCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:26:51.54573+00:00
-- url     : https://prove2.me/submissions/30e57963-0864-4b1d-aff4-30cd8e5a8dec

import Theorems.hex_88.hex_53.Thm_Tile_Construction_Select_Select_BF_out_scan2
import Theorems.hex_1e.hex_3c.Thm_Tile_Construction_Select_Select_BF_out_scan5
import Theorems.hex_ae.hex_b0.Thm_Tile_Construction_Select_Select_BF_out_scan1
import Theorems.hex_48.hex_5d.Thm_Tile_Construction_Select_Select_BF_out_scan0
import Theorems.hex_24.hex_0c.Thm_Tile_Construction_Select_Select_BF_out_scan3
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
import Mathlib.Data.List.Basic
import Init.Core
import Init.Data.List.Basic
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Scan
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- A boolean `all` over a list follows from `all` over consecutive chunks of
length `k` (used to split large kernel certificates). -/
theorem all_of_chunks {α : Type} (p : α → Bool) (k : ℕ) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n * k →
      (∀ i < n, ((l.drop (i * k)).take k).all p = true) → l.all p = true := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this; rfl
  | succ n ih =>
      intro l hl h
      rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega), ih _ ?_ fun i hi => ?_⟩
      · simp only [List.length_drop]
        have : (n + 1) * k = n * k + k := Nat.succ_mul n k
        omega
      · have := h (i + 1) (by omega)
        rwa [List.drop_drop, show k + i * k = (i + 1) * k by rw [Nat.succ_mul]; omega]

namespace Data

variable (D : Data)

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Fast
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Checker.IndexTree

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT optsT keyT_eq optsT_eq build build_spec)

section Tree

variable (t : T Rec)

end Tree

namespace Data

variable (D : Data) (h : TreeOK D)

include h

end Data

section Codes

variable {σ : Type}

theorem codeSearch_mem (K : KeyCode σ) (k : ℕ) :
    ∀ (t : T (σ × ℕ)) (c : ℕ), codeSearch K k t = some c →
      ∃ y ∈ t.toList, K.code y.1 = k ∧ y.2 = c
  | .leaf, _, h => by simp [codeSearch] at h
  | .node _ l v r, c, h => by
      unfold codeSearch at h
      by_cases h1 : k < K.code v.1
      · rw [if_pos h1] at h
        obtain ⟨y, hy, hk, hc⟩ := codeSearch_mem K k l c h
        exact ⟨y, by simp [T.toList, hy], hk, hc⟩
      · rw [if_neg h1] at h
        by_cases h2 : k = K.code v.1
        · rw [if_pos h2] at h
          exact ⟨v, by simp [T.toList], h2.symm, Option.some.inj h⟩
        · rw [if_neg h2] at h
          obtain ⟨y, hy, hk, hc⟩ := codeSearch_mem K k r c h
          exact ⟨y, by simp [T.toList, hy], hk, hc⟩

theorem codesSortedB_lt : ∀ (a : ℕ) (l : List ℕ), codesSortedB (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, x, hx => by simp at hx
  | a, b :: l, h, x, hx => by
      simp only [codesSortedB, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (codesSortedB_lt b l h.2 x hx)

theorem codesSortedB_nodup : ∀ l : List ℕ, codesSortedB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: l, h => by
      refine List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (codesSortedB_lt a _ h a hm), ?_⟩
      simp only [codesSortedB, Bool.and_eq_true] at h
      exact codesSortedB_nodup (b :: l) h.2

theorem lookupCode_of_mem [DecidableEq σ] :
    ∀ (ct : List (σ × ℕ)) (q : σ) (c : ℕ), (ct.map Prod.fst).Nodup → (q, c) ∈ ct →
      lookupCode ct q = some c
  | [], _, _, _, h => by simp at h
  | x :: l, q, c, hnd, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      unfold lookupCode
      by_cases hx : x.1 = q
      · rw [List.find?_cons, show decide (x.1 = q) = true by simp [hx]]
        rcases List.mem_cons.mp h with h | h
        · rw [← h]
          rfl
        · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) (hx ▸ hnd.1)
      · rw [List.find?_cons, show decide (x.1 = q) = false by simp [hx]]
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [← h]) hx
        · exact lookupCode_of_mem l q c hnd.2 h

/-- **Binary search finds what `lookupCode` finds** on a code table fit for it. -/
theorem lookupCode_of_codeLookup [DecidableEq σ] (K : KeyCode σ) {ct : List (σ × ℕ)}
    (hc : codesOK K ct = true) {q : σ} {c : ℕ} (h : codeLookup K (codeTree ct) q = some c) :
    lookupCode ct q = some c := by
  simp only [codesOK, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hc
  obtain ⟨⟨hok, hs⟩, hb⟩ := hc
  have hl : (codeTree ct).toList = ct := by
    have := (build_spec 10 ct).1
    rwa [hb, List.append_nil] at this
  unfold codeLookup at h
  by_cases hq : K.ok q = true
  · rw [if_pos hq] at h
    obtain ⟨y, hy, hk, hyc⟩ := codeSearch_mem K _ _ c h
    rw [hl] at hy
    have hyq : y.1 = q := K.inj _ _ (hok y hy) hq hk
    have hnd : (ct.map Prod.fst).Nodup := by
      have h2 := codesSortedB_nodup _ hs
      rw [show (ct.map fun x => K.code x.1) = (ct.map Prod.fst).map K.code by
        simp [List.map_map]] at h2
      exact List.Pairwise.of_map K.code (fun a b hab he => hab (he ▸ rfl)) h2
    refine lookupCode_of_mem ct q c hnd ?_
    rw [← hyq, ← hyc]
    exact hy
  · rw [if_neg hq] at h
    exact absurd h (by simp)

end Codes

section Fast

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- **One row of the fast check gives the row of the symbol check.** -/
theorem Data.rowCheckB_of_fast (D : Data) (hT : TreeOK D) (K : KeyCode σ) {ct : List (σ × ℕ)}
    (hc : codesOK K ct = true) (x : σ × ℕ)
    (h : rowCheckF step adm alpha (recTree D) K (codeTree ct) x = true) :
    D.rowCheckB step adm alpha ct x = true := by
  unfold rowCheckF at h
  unfold Data.rowCheckB
  rw [List.all_eq_true] at h ⊢
  intro s hs
  have h1 := h s hs
  revert h1
  cases ha : adm x.1 s
  · intro _
    rfl
  · simp only [Bool.not_true, Bool.false_or]
    cases hl : codeLookup K (codeTree ct) (step x.1 s).2 with
    | none => intro h1; exact absurd h1 (by simp)
    | some c' =>
        intro h1
        rw [lookupCode_of_codeLookup K hc hl, ← Data.tableScan_eq_tree D hT]
        exact h1

/-- **The fast symbol check gives the symbol check** (`scanCheckB`). -/
theorem Data.scanCheckB_of_fast (D : Data) (hT : TreeOK D) (K : KeyCode σ) {ct : List (σ × ℕ)}
    (hc : codesOK K ct = true)
    (h : ct.all (rowCheckF step adm alpha (recTree D) K (codeTree ct)) = true) :
    D.scanCheckB step adm alpha ct = true := by
  unfold Data.scanCheckB
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => D.rowCheckB_of_fast step adm alpha hT K hc x (h x hx)

end Fast

section Cells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (tripleKey)

namespace Data

variable (D : Data)

end Data

end Cells

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF0eOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_codes : codesOK outKeyCode (outCodeOf outCode) = true := by decide +kernel

theorem out_scan4 : (((outCodeOf outCode).drop (4 * 64)).take 64).all
    (rowCheckF (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (Tile.Construction.Select.TraceTable.recTree data) outKeyCode
      (codeTree (outCodeOf outCode))) = true := by
  decide +kernel

theorem out_scan6 : (((outCodeOf outCode).drop (6 * 64)).take 64).all
    (rowCheckF (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (Tile.Construction.Select.TraceTable.recTree data) outKeyCode
      (codeTree (outCodeOf outCode))) = true := by
  decide +kernel

theorem out_scan7 : (((outCodeOf outCode).drop (7 * 64)).take 64).all
    (rowCheckF (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (Tile.Construction.Select.TraceTable.recTree data) outKeyCode
      (codeTree (outCodeOf outCode))) = true := by
  decide +kernel

theorem out_codeLen : (outCodeOf outCode).length ≤ 8 * 64 := by decide +kernel

/-- **The OUT symbol check** (8 fast kernel chunks of 64 codes). -/
theorem out_scanCheck_proof :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  Data.scanCheckB_of_fast (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet data treeOK
    outKeyCode out_codes
    (all_of_chunks _ 64 8 _ out_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact out_scan0
      | 1, _ => exact out_scan1
      | 2, _ => exact out_scan2
      | 3, _ => exact out_scan3
      | 4, _ => exact out_scan4
      | 5, _ => exact out_scan5
      | 6, _ => exact out_scan6
      | 7, _ => exact out_scan7
      | _ + 8, h => exact absurd h (by omega))

end Tile.Construction.Select.Select.BF



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  @Tile.Construction.Select.Select.BF.out_scanCheck_proof
end
