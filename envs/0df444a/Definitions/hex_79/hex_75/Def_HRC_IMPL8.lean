-- Prove2me | Definitions.hex_79.hex_75.Def_HRC_IMPL8
-- name    : HRC_IMPL8
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:53:41.103083+00:00
-- url     : https://prove2.me/theorems/7975e699-838d-5113-b741-9fcceead7c77
-- title:
--   Hypergraph recovery library, part IMPL8 (IMPL)
-- statement:
--   Part `HRC_IMPL8` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.K2.Basic`: IMPL-K2 (1): certificates for `getD` (binary index), `sampU` (AS colour classes), `adjB`, `nbrs`, `starL`, `incL`
--
--   - `Solutions.IMPL.K2.Sort`: IMPL-K2 (2): lexicographic comparison and insertion sort of `List (List ℕ)` (`LS`)
--
--   - `Solutions.IMPL.SYN.MeasOrc`: IMPL-SYN / MeasOrc — the ORC fragment coefficients in first-order form
--
--   It builds on the parts `HRC_IMPL4`, `HRC_IMPL5`, `HRC_ORC1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_32.hex_cb.Def_HRC_IMPL4
import Definitions.hex_53.hex_48.Def_HRC_IMPL5
import Definitions.hex_74.hex_4d.Def_HRC_ORC1

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.K2
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL.FLOW HypRecov.K2
variable {α : Type}
abbrev encPN : ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
abbrev encC : List (ℕ × ℕ) ↪ List Bool := encList encPN
theorem LS.beq' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ} (hf : LS f encIn Turing.MultiTapeTM.encNat)
    (hg : LS g encIn Turing.MultiTapeTM.encNat) : LS (fun x => f x == g x) encIn encBool :=
  (LS.eq' hf hg).congr fun x => by rw [Bool.eq_iff_iff]; simp
theorem LS.bne : LS (fun p : Bool × Bool => p.1 != p.2) (encPair encBool encBool) encBool :=
  LS.of_finite _
theorem length_encList_sub_range {l : List ℕ} {n : ℕ} (hl : l.Sublist (List.range n)) :
    (encList Turing.MultiTapeTM.encNat l).length ≤ n * (2 * n.bits.length + 1) :=
  (length_encList_sublist Turing.MultiTapeTM.encNat hl).trans (length_encList_range_le n)
theorem filter_range_sublist (n : ℕ) (p : ℕ → Bool) : ((List.range n).filter p).Sublist (List.range n) :=
  List.filter_sublist
def gdStep (s : (ℕ × ℕ) × α) (a : α) : (ℕ × ℕ) × α :=
  ((s.1.1, s.1.2 + 1), if s.1.2 = s.1.1 then a else s.2)
theorem foldl_gdStep (t : ℕ) : ∀ (l : List α) (c : ℕ) (x : α),
    l.foldl gdStep ((t, c), x) = ((t, c + l.length), if c ≤ t then l.getD (t - c) x else x)
  | [], c, x => by simp
  | a :: l, c, x => by
    rw [List.foldl_cons]
    simp only [gdStep]
    rw [foldl_gdStep t l (c + 1)]
    refine Prod.ext (Prod.ext rfl (by simp only [List.length_cons]; omega)) ?_
    dsimp only
    rcases lt_trichotomy c t with h | rfl | h
    · obtain ⟨k, rfl⟩ : ∃ k, t = c + 1 + k := ⟨t - (c + 1), by omega⟩
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega),
        show c + 1 + k - c = k + 1 by omega, show c + 1 + k - (c + 1) = k by omega]
      simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem length_enc_getD_le (enc : α ↪ List Bool) (l : List α) (j : ℕ) (d : α) :
    (enc (l.getD j d)).length ≤ (encList enc l).length + (enc d).length := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[j]? with _ | a
  · simp
  · have := length_le_encList_of_mem enc (List.mem_of_getElem? h)
    simp only [Option.getD_some]; omega
theorem getD_ls {enc : α ↪ List Bool} (d : α) :
    LS (fun p : List α × ℕ => p.1.getD p.2 d) (encPair (encList enc) Turing.MultiTapeTM.encNat) enc := by
  have hite : LS (fun q : ((ℕ × ℕ) × α) × α => if q.1.1.2 = q.1.1.1 then q.2 else q.1.2)
      (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) enc) enc) enc :=
    (LS.ite (LS.eq' (LS.snd.comp (LS.fst.comp LS.fst))
        (LS.fst.comp (LS.fst.comp LS.fst))) LS.snd (LS.snd.comp LS.fst)).congr fun q => by
      simp only [decide_eq_true_eq]
  have hstep : LS (fun q : ((ℕ × ℕ) × α) × α => gdStep q.1 q.2)
      (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) enc) enc) (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) enc) :=
    ((LS.fst.comp (LS.fst.comp LS.fst)).prod (LS.add' (LS.snd.comp (LS.fst.comp LS.fst))
      (LS.const 1))).prod hite
  have hl : LS (fun p : List α × ℕ => p.1) (encPair (encList enc) Turing.MultiTapeTM.encNat) (encList enc) := LS.fst
  have hi : LS (fun p : List α × ℕ => ((p.2, 0), d)) (encPair (encList enc) Turing.MultiTapeTM.encNat)
      (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) enc) := (LS.snd.prod (LS.const 0)).prod (LS.const d)
  have h := LS.foldl (encA := enc) (encL := encList enc) hl hi hstep
    ⟨(enc d).length + 6, fun p i hi => by
      rw [foldl_gdStep]
      have h1 := length_enc_getD_le enc (p.1.take i) (p.2 - 0) d
      have h2 := length_encList_take_le enc p.1 i
      have h3 := length_le_length_encList enc p.1
      have h4 := length_bits_le_self (0 + (p.1.take i).length)
      have h5 : (p.1.take i).length ≤ p.1.length := List.length_take_le' i p.1
      simp only [length_encPair, encNat_apply] at *
      have h6 : (enc (if 0 ≤ p.2 then (p.1.take i).getD (p.2 - 0) d else d)).length ≤
          (encList enc p.1).length + (enc d).length := by
        rw [if_pos (Nat.zero_le _)]; omega
      nlinarith⟩
  refine (LS.snd.comp h).congr fun p => ?_
  show (p.1.foldl gdStep ((p.2, 0), d)).2 = _
  rw [foldl_gdStep]; simp
abbrev encSU : ℕ × List (List ℕ) × ℕ × ℕ ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair (encList encNL) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
def Φrg (n : ℕ) : ℕ := (n + 1) * (n.bits.length + 1)
theorem range_cs {γ : Type} {encIn : γ ↪ List Bool} {Φ : γ → ℕ} {m : γ → ℕ}
    (hm : LS m encIn Turing.MultiTapeTM.encNat) (hΦ : ∀ x, Φrg (m x) ≤ Φ x) :
    CS Φ (fun x => List.range (m x)) encIn encNL :=
  CS.range (CS.of_LS hm) ⟨1, fun x => by have := hΦ x; unfold Φrg at this; omega⟩
theorem sampU_cs : CS (fun x : ℕ × List (List ℕ) × ℕ × ℕ => Φrg x.1)
    (fun x : ℕ × List (List ℕ) × ℕ × ℕ => sampU x.1 x.2.1 x.2.2.1 x.2.2.2) encSU encNL := by
  have hrow : LS (fun x : ℕ × List (List ℕ) × ℕ × ℕ => (x.2.1.getD x.2.2.1 [], x.2.2.2)) encSU
      (encPair encNL Turing.MultiTapeTM.encNat) :=
    ((getD_ls []).comp ((LS.fst.comp LS.snd).prod (LS.fst.comp (LS.snd.comp LS.snd)))).prod
      (LS.snd.comp (LS.snd.comp LS.snd))
  have ht : LS (fun q : (List ℕ × ℕ) × ℕ => q.1.1.getD q.2 0 == q.1.2)
      (encPair (encPair encNL Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    LS.beq' ((getD_ls 0).comp ((LS.fst.comp LS.fst).prod LS.snd)) (LS.snd.comp LS.fst)
  exact LS.compCS (LS.filterP ht) (CS.prod (CS.of_LS hrow) (range_cs LS.fst fun _ => le_rfl))
theorem adjB_ls : LS (fun q : List (ℕ × ℕ) × ℕ × ℕ => adjB q.1 q.2.1 q.2.2)
    (encPair encC encPN) encBool := by
  have ht : LS (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      (z.2.1 == z.1.1 && z.2.2 == z.1.2) || (z.2.1 == z.1.2 && z.2.2 == z.1.1))
      (encPair encPN encPN) encBool :=
    LS.or' (LS.and' (LS.beq' (LS.fst.comp LS.snd) (LS.fst.comp LS.fst))
        (LS.beq' (LS.snd.comp LS.snd) (LS.snd.comp LS.fst)))
      (LS.and' (LS.beq' (LS.fst.comp LS.snd) (LS.snd.comp LS.fst))
        (LS.beq' (LS.snd.comp LS.snd) (LS.fst.comp LS.fst)))
  have hany := (LS.anyP ht).comp (LS.snd.prod (LS.fst (enc₁ := encC) (enc₂ := encPN)))
  exact LS.and' (LS.not' (LS.beq' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd))) hany
abbrev encNCw : ℕ × List (ℕ × ℕ) × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair encC Turing.MultiTapeTM.encNat)
theorem nbrs_cs : CS (fun x : ℕ × List (ℕ × ℕ) × ℕ => Φrg x.1)
    (fun x : ℕ × List (ℕ × ℕ) × ℕ => nbrs x.1 x.2.1 x.2.2) encNCw encNL := by
  have ht : LS (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => adjB q.1.1 q.1.2 q.2)
      (encPair (encPair encC Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    adjB_ls.comp ((LS.fst.comp LS.fst).prod ((LS.snd.comp LS.fst).prod LS.snd))
  exact LS.compCS (LS.filterP ht) (CS.prod (CS.of_LS LS.snd) (range_cs LS.fst fun _ => le_rfl))
theorem nbrs_sublist (n : ℕ) (C : List (ℕ × ℕ)) (w : ℕ) : (nbrs n C w).Sublist (List.range n) :=
  List.filter_sublist
theorem length_encList_nbrs_le (n : ℕ) (C : List (ℕ × ℕ)) (w : ℕ) :
    (encList Turing.MultiTapeTM.encNat (nbrs n C w)).length ≤ n * (2 * n.bits.length + 1) :=
  length_encList_sub_range (nbrs_sublist n C w)
def partners (C : List (ℕ × ℕ)) (w : ℕ) : List ℕ :=
  C.filterMap (fun p => if p.1 = w then some p.2 else if p.2 = w then some p.1 else none)
theorem nbrs_subset_partners (n : ℕ) (C : List (ℕ × ℕ)) (w : ℕ) : nbrs n C w ⊆ partners C w := by
  intro y hy
  simp only [nbrs, List.mem_filter, List.mem_range] at hy
  obtain ⟨hne, h⟩ := (adjB_iff C w y).1 hy.2
  simp only [partners, List.mem_filterMap]
  rcases h with h | h
  · exact ⟨_, h, by simp⟩
  · exact ⟨_, h, by simp [Ne.symm hne]⟩
theorem length_partners (C : List (ℕ × ℕ)) (w : ℕ) :
    (partners C w).length = C.countP (fun p => decide (p.1 = w) || decide (p.2 = w)) := by
  induction C with
  | nil => rfl
  | cons p C ih =>
    simp only [partners, List.filterMap_cons, List.countP_cons] at ih ⊢
    by_cases h1 : p.1 = w
    · simp [h1, ih]
    · by_cases h2 : p.2 = w
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]
theorem length_nbrs_le (n : ℕ) (C : List (ℕ × ℕ)) (w : ℕ) :
    (nbrs n C w).length ≤ C.countP (fun p => decide (p.1 = w) || decide (p.2 = w)) := by
  rw [← length_partners]
  have hnd : (nbrs n C w).Nodup := (List.nodup_range).sublist (nbrs_sublist n C w)
  have := sum_le_of_nodup_subset (fun _ => 1) hnd (nbrs_subset_partners n C w)
  simpa using this
theorem sum_ite_le_two (l : List ℕ) (hl : l.Nodup) (a b : ℕ) :
    (l.map fun w => if (decide (a = w) || decide (b = w)) = true then 1 else 0).sum ≤ 2 := by
  rw [sum_ite_one]
  have hnd : (l.filter fun w => decide (a = w) || decide (b = w)).Nodup := hl.filter _
  have hs : (l.filter fun w => decide (a = w) || decide (b = w)) ⊆ [a, b] := by
    intro y hy
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy.2 with rfl | rfl <;> simp
  have := sum_le_of_nodup_subset (fun _ => 1) hnd hs
  simp at this
  exact this
theorem sum_countP_le (n : ℕ) : ∀ C : List (ℕ × ℕ),
    ((List.range n).map fun w => C.countP (fun p => decide (p.1 = w) || decide (p.2 = w))).sum ≤
      2 * C.length
  | [] => by simp
  | p :: C => by
    have ih := sum_countP_le n C
    simp only [List.countP_cons, List.sum_map_add, List.length_cons]
    have := sum_ite_le_two (List.range n) List.nodup_range p.1 p.2
    omega
theorem sum_length_nbrs_le (n : ℕ) (C : List (ℕ × ℕ)) :
    ((List.range n).map fun w => (nbrs n C w).length).sum ≤ 2 * C.length := by
  refine le_trans ?_ (sum_countP_le n C)
  exact List.sum_le_sum fun w _ => length_nbrs_le n C w
def ΦSt (n m : ℕ) : ℕ := (n + m + 1) * (n.bits.length + 1)
abbrev encNC : ℕ × List (ℕ × ℕ) ↪ List Bool := encPair Turing.MultiTapeTM.encNat encC
theorem length_encList_lt_le (l : List ℕ) (n : ℕ) (h : ∀ y ∈ l, y < n) :
    (encList Turing.MultiTapeTM.encNat l).length ≤ l.length * (2 * n.bits.length + 1) :=
  length_encList_le Turing.MultiTapeTM.encNat l fun a ha => by
    simpa using length_bits_le_of_le' (h a ha).le
theorem length_encH_starL (n : ℕ) (C : List (ℕ × ℕ)) :
    (encH (starL n C)).length ≤ 26 * ΦSt n C.length := by
  rw [length_encList', HypRecov.K2.starL, List.map_map]
  have hterm : ∀ w ∈ List.range n,
      ((fun a : List ℕ × ℕ => 2 * (encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat a).length + 1) ∘
        fun w => (w :: nbrs n C w, 1)) w ≤ 13 * (n.bits.length + 1) * (1 + (nbrs n C w).length) := by
    intro w hw
    simp only [Function.comp_apply, length_encPair, encNat_apply]
    have h1 := length_encList_lt_le (w :: nbrs n C w) n (by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa using hw
      · exact List.mem_range.1 ((nbrs_sublist n C w).subset hy))
    have h2 : (Nat.bits 1).length = 1 := by decide
    simp only [List.length_cons] at h1
    rw [h2]
    nlinarith
  refine (List.sum_le_sum hterm).trans ?_
  have hs := sum_length_nbrs_le n C
  have : ((List.range n).map fun w => 13 * (n.bits.length + 1) * (1 + (nbrs n C w).length)).sum =
      13 * (n.bits.length + 1) * (n + ((List.range n).map fun w => (nbrs n C w).length).sum) := by
    rw [List.sum_map_mul_left, List.sum_map_add]
    simp
  rw [this]
  unfold ΦSt
  nlinarith
theorem starL_cs : CS (fun x : ℕ × List (ℕ × ℕ) => ΦSt x.1 x.2.length)
    (fun x : ℕ × List (ℕ × ℕ) => starL x.1 x.2) encNC encH := by
  have hg : CS (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => Φrg q.1.1)
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => (q.2 :: nbrs q.1.1 q.1.2 q.2, 1))
      (encPair encNC Turing.MultiTapeTM.encNat) (encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) := by
    have hn : CS (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => Φrg q.1.1)
        (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => nbrs q.1.1 q.1.2 q.2) (encPair encNC Turing.MultiTapeTM.encNat) encNL :=
      CS.comp nbrs_cs (CS.of_LS ((LS.fst.comp LS.fst).prod ((LS.snd.comp LS.fst).prod LS.snd)))
        ⟨1, fun q => by dsimp only; omega⟩
    exact CS.prod (LS.compCS (HypRecov.IMPL.FLOW.LS.cons (enc := Turing.MultiTapeTM.encNat))
      (CS.prod (CS.of_LS LS.snd) hn)) (CS.const 1)
  refine CS.mapWith hg (CS.id) (range_cs LS.fst fun x => ?_) ⟨1, fun x a _ => ?_⟩
    ⟨26, fun x => ?_⟩
  · unfold Φrg ΦSt; exact Nat.mul_le_mul_right _ (by omega)
  · unfold Φrg ΦSt; dsimp only
    have : (x.1 + 1) * (x.1.bits.length + 1) ≤ (x.1 + x.2.length + 1) * (x.1.bits.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have := length_encH_starL x.1 x.2
    dsimp only
    exact this.trans (by omega)
def incLR (rg : List ℕ) (C : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  rg.filter (fun x => rg.any (fun y => adjB C x y && (S.contains x != S.contains y)))
abbrev encRCS : List ℕ × List (ℕ × ℕ) × List ℕ ↪ List Bool := encPair encNL (encPair encC encNL)
theorem incLR_ls : LS (fun z : List ℕ × List (ℕ × ℕ) × List ℕ => incLR z.1 z.2.1 z.2.2) encRCS encNL := by
  have ht2 : LS (fun z : (List (ℕ × ℕ) × List ℕ × ℕ) × ℕ =>
      adjB z.1.1 z.1.2.2 z.2 && (z.1.2.1.contains z.1.2.2 != z.1.2.1.contains z.2))
      (encPair (encPair encC (encPair encNL Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat) encBool :=
    LS.and' (adjB_ls.comp ((LS.fst.comp LS.fst).prod
        ((LS.snd.comp (LS.snd.comp LS.fst)).prod LS.snd)))
      (LS.bne.comp ((LS.natContains.comp ((LS.snd.comp (LS.snd.comp LS.fst)).prod
          (LS.fst.comp (LS.snd.comp LS.fst)))).prod
        (LS.natContains.comp (LS.snd.prod (LS.fst.comp (LS.snd.comp LS.fst))))))
  have ht1 : LS (fun q : (List ℕ × List (ℕ × ℕ) × List ℕ) × ℕ =>
      q.1.1.any (fun y => adjB q.1.2.1 q.2 y && (q.1.2.2.contains q.2 != q.1.2.2.contains y)))
      (encPair encRCS Turing.MultiTapeTM.encNat) encBool :=
    (LS.anyP ht2).comp (((LS.fst.comp (LS.snd.comp LS.fst)).prod
      ((LS.snd.comp (LS.snd.comp LS.fst)).prod LS.snd)).prod (LS.fst.comp LS.fst))
  exact (LS.filterP ht1).comp (LS.id.prod LS.fst)
abbrev encNCS : ℕ × List (ℕ × ℕ) × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair encC encNL)
theorem incL_cs : CS (fun x : ℕ × List (ℕ × ℕ) × List ℕ => Φrg x.1)
    (fun x : ℕ × List (ℕ × ℕ) × List ℕ => incL x.1 x.2.1 x.2.2) encNCS encNL :=
  LS.compCS incLR_ls (CS.prod (range_cs LS.fst fun _ => le_rfl) (CS.of_LS LS.snd))
theorem incL_sublist (n : ℕ) (C : List (ℕ × ℕ)) (S : List ℕ) : (incL n C S).Sublist (List.range n) :=
  List.filter_sublist
end HypRecov.IMPL.K2

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.K2
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL.FLOW
def lexStep (s : List ℕ × Option Bool) (a : ℕ) : List ℕ × Option Bool :=
  if s.2.isSome then s
  else if s.1.isEmpty then (s.1, some false)
  else if decide (a < s.1.headD 0) then (s.1, some true)
  else if decide (s.1.headD 0 < a) then (s.1, some false)
  else (s.1.tail, none)
def lexFin (s : List ℕ × Option Bool) : Bool :=
  if s.2.isSome then s.2.getD false else !s.1.isEmpty
def lexLt (l₁ l₂ : List ℕ) : Bool := lexFin (l₁.foldl lexStep (l₂, none))
theorem foldl_lexStep_some : ∀ (l : List ℕ) (r : List ℕ) (c : Bool),
    l.foldl lexStep (r, some c) = (r, some c)
  | [], _, _ => rfl
  | a :: l, r, c => by
    rw [List.foldl_cons]
    have : lexStep (r, some c) a = (r, some c) := by simp [lexStep]
    rw [this, foldl_lexStep_some l]
theorem lexLt_eq : ∀ (l₁ l₂ : List ℕ), lexLt l₁ l₂ = decide (l₁ < l₂)
  | [], [] => by simp [lexLt, lexFin]
  | [], b :: t => by simp [lexLt, lexFin]
  | a :: l, [] => by
    simp only [lexLt, List.foldl_cons]
    have : lexStep ([], none) a = ([], some false) := by simp [lexStep]
    rw [this, foldl_lexStep_some]
    simp [lexFin]
  | a :: l, b :: t => by
    simp only [lexLt, List.foldl_cons]
    by_cases h1 : a < b
    · have : lexStep (b :: t, none) a = (b :: t, some true) := by simp [lexStep, h1]
      rw [this, foldl_lexStep_some]
      simp [lexFin, List.cons_lt_cons_iff, h1]
    · by_cases h2 : b < a
      · have : lexStep (b :: t, none) a = (b :: t, some false) := by simp [lexStep, h1, h2]
        rw [this, foldl_lexStep_some]
        have : a ≠ b := by omega
        simp [lexFin, List.cons_lt_cons_iff, h1, this]
      · have hab : a = b := by omega
        subst hab
        have : lexStep (a :: t, none) a = (t, none) := by simp [lexStep]
        rw [this]
        have := lexLt_eq l t
        simp only [lexLt] at this
        rw [this]
        simp [List.cons_lt_cons_iff]
theorem foldl_lexStep_sublist : ∀ (l : List ℕ) (s : List ℕ × Option Bool),
    (l.foldl lexStep s).1.Sublist s.1
  | [], _ => List.Sublist.refl _
  | a :: l, s => by
    rw [List.foldl_cons]
    refine (foldl_lexStep_sublist l _).trans ?_
    unfold lexStep
    split_ifs
    · exact List.Sublist.refl _
    · exact List.Sublist.refl _
    · exact List.Sublist.refl _
    · exact List.Sublist.refl _
    · exact List.tail_sublist _
abbrev encLS : List ℕ × Option Bool ↪ List Bool := encPair encNL (encOption encBool)
theorem lexStep_ls : LS (fun q : (List ℕ × Option Bool) × ℕ => lexStep q.1 q.2)
    (encPair encLS Turing.MultiTapeTM.encNat) encLS := by
  have hr : LS (fun q : (List ℕ × Option Bool) × ℕ => q.1.1) (encPair encLS Turing.MultiTapeTM.encNat) encNL :=
    LS.fst.comp LS.fst
  have hs : LS (fun q : (List ℕ × Option Bool) × ℕ => q.1) (encPair encLS Turing.MultiTapeTM.encNat) encLS := LS.fst
  have ha : LS (fun q : (List ℕ × Option Bool) × ℕ => q.2) (encPair encLS Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := LS.snd
  have hh : LS (fun q : (List ℕ × Option Bool) × ℕ => q.1.1.headD 0) (encPair encLS Turing.MultiTapeTM.encNat)
      Turing.MultiTapeTM.encNat := (HypRecov.IMPL.LS.headD 0).comp hr
  exact LS.ite (LS.optionIsSome.comp (LS.snd.comp LS.fst)) hs
    (LS.ite (HypRecov.IMPL.LS.isEmpty.comp hr) (hr.prod (LS.const (some false)))
      (LS.ite (LS.lt' ha hh) (hr.prod (LS.const (some true)))
        (LS.ite (LS.lt' hh ha) (hr.prod (LS.const (some false)))
          ((HypRecov.IMPL.LS.tail.comp hr).prod (LS.const none)))))
theorem lexLt_ls : LS (fun p : List ℕ × List ℕ => lexLt p.1 p.2) (encPair encNL encNL) encBool := by
  have hfin : LS lexFin encLS encBool :=
    LS.ite (LS.optionIsSome.comp LS.snd) ((LS.optionGetD false).comp LS.snd)
      (LS.not' (HypRecov.IMPL.LS.isEmpty.comp LS.fst))
  have hl : LS (fun p : List ℕ × List ℕ => p.1) (encPair encNL encNL) encNL := LS.fst
  have hi : LS (fun p : List ℕ × List ℕ => ((p.2, none) : List ℕ × Option Bool))
      (encPair encNL encNL) encLS := LS.snd.prod (LS.const none)
  have h := LS.foldl (encA := Turing.MultiTapeTM.encNat) (encL := encNL) hl hi lexStep_ls ⟨3, fun p i _ => by
    have h1 : (encNL ((p.1.take i).foldl lexStep (p.2, none)).1).length ≤ (encNL p.2).length :=
      length_encList_sublist Turing.MultiTapeTM.encNat (foldl_lexStep_sublist (p.1.take i) (p.2, none))
    have h2 : (encOption encBool ((p.1.take i).foldl lexStep (p.2, none)).2).length ≤ 2 := by
      rcases ((p.1.take i).foldl lexStep (p.2, none)).2 with _ | c <;> simp
    rw [length_encPair]
    simp only [length_encPair] at *
    omega⟩
  exact hfin.comp h
theorem decide_le_eq (a b : List ℕ) : decide (a ≤ b) = !lexLt b a := by
  rw [lexLt_eq, Bool.eq_iff_iff]; simp [not_lt]
def oiStep (s : List ℕ × Bool × List (List ℕ)) (b : List ℕ) : List ℕ × Bool × List (List ℕ) :=
  if !s.2.1 && !lexLt b s.1 then (s.1, true, s.2.2 ++ [s.1] ++ [b]) else (s.1, s.2.1, s.2.2 ++ [b])
def oiFin (s : List ℕ × Bool × List (List ℕ)) : List (List ℕ) :=
  if s.2.1 then s.2.2 else s.2.2 ++ [s.1]
theorem foldl_oiStep_true (a : List ℕ) : ∀ (l : List (List ℕ)) (out : List (List ℕ)),
    l.foldl oiStep (a, true, out) = (a, true, out ++ l)
  | [], out => by simp
  | b :: l, out => by
    rw [List.foldl_cons]
    have : oiStep (a, true, out) b = (a, true, out ++ [b]) := by simp [oiStep]
    rw [this, foldl_oiStep_true a l]
    simp
theorem foldl_oiStep (a : List ℕ) : ∀ (l : List (List ℕ)) (out : List (List ℕ)),
    oiFin (l.foldl oiStep (a, false, out)) = out ++ l.orderedInsert (· ≤ ·) a
  | [], out => by simp [oiFin]
  | b :: l, out => by
    rw [List.foldl_cons, List.orderedInsert_cons]
    by_cases h : a ≤ b
    · have : oiStep (a, false, out) b = (a, true, out ++ [a] ++ [b]) := by
        have h' := decide_le_eq a b
        simp only [h, decide_true] at h'
        simp [oiStep, ← h']
      rw [this, foldl_oiStep_true, if_pos h]
      simp [oiFin]
    · have : oiStep (a, false, out) b = (a, false, out ++ [b]) := by
        have h' := decide_le_eq a b
        simp only [h, decide_false] at h'
        simp [oiStep, ← h']
      rw [this, foldl_oiStep a l, if_neg h]
      simp
theorem foldl_oiStep_shape (a : List ℕ) : ∀ (l : List (List ℕ)) (out : List (List ℕ)),
    ∃ ins res, l.foldl oiStep (a, false, out) = (a, ins, out ++ res) ∧
      (res = l ∨ res.Perm (a :: l))
  | [], out => ⟨false, [], by simp⟩
  | b :: l, out => by
    rw [List.foldl_cons]
    by_cases h : (!false && !lexLt b a) = true
    · have : oiStep (a, false, out) b = (a, true, out ++ [a] ++ [b]) := by
        simp only [oiStep]; rw [if_pos h]
      rw [this, foldl_oiStep_true]
      exact ⟨true, a :: b :: l, by simp, Or.inr (List.Perm.refl _)⟩
    · have : oiStep (a, false, out) b = (a, false, out ++ [b]) := by
        simp only [oiStep]; rw [if_neg h]
      rw [this]
      obtain ⟨ins, res, h1, h2⟩ := foldl_oiStep_shape a l (out ++ [b])
      refine ⟨ins, b :: res, by rw [h1]; simp, ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr ((h2.cons b).trans (List.Perm.swap a b l))
theorem length_encList_perm {α : Type} (enc : α ↪ List Bool) {l l' : List α} (h : l.Perm l') :
    (encList enc l).length = (encList enc l').length := by
  rw [length_encList', length_encList']
  exact (h.map _).sum_eq
abbrev encOI : List ℕ × Bool × List (List ℕ) ↪ List Bool :=
  encPair encNL (encPair encBool (encList encNL))
theorem oiStep_ls : LS (fun q : (List ℕ × Bool × List (List ℕ)) × List ℕ => oiStep q.1 q.2)
    (encPair encOI encNL) encOI := by
  have ha : LS (fun q : (List ℕ × Bool × List (List ℕ)) × List ℕ => q.1.1) (encPair encOI encNL)
      encNL := LS.fst.comp LS.fst
  have hins : LS (fun q : (List ℕ × Bool × List (List ℕ)) × List ℕ => q.1.2.1)
      (encPair encOI encNL) encBool := LS.fst.comp (LS.snd.comp LS.fst)
  have hout : LS (fun q : (List ℕ × Bool × List (List ℕ)) × List ℕ => q.1.2.2)
      (encPair encOI encNL) (encList encNL) := LS.snd.comp (LS.snd.comp LS.fst)
  have hb : LS (fun q : (List ℕ × Bool × List (List ℕ)) × List ℕ => q.2) (encPair encOI encNL)
      encNL := LS.snd
  have hcond : LS (fun q : (List ℕ × Bool × List (List ℕ)) × List ℕ => !q.1.2.1 && !lexLt q.2 q.1.1)
      (encPair encOI encNL) encBool := LS.and' (LS.not' hins) (LS.not' (lexLt_ls.comp (hb.prod ha)))
  have hsnoc := HypRecov.IMPL.FLOW.LS.snoc (enc := encNL)
  exact LS.ite hcond (ha.prod ((LS.const true).prod
      (hsnoc.comp ((hsnoc.comp (hout.prod ha)).prod hb))))
    (ha.prod (hins.prod (hsnoc.comp (hout.prod hb))))
theorem orderedInsert_ls : LS (fun p : List (List ℕ) × List ℕ => p.1.orderedInsert (· ≤ ·) p.2)
    (encPair (encList encNL) encNL) (encList encNL) := by
  have hfin : LS oiFin encOI (encList encNL) :=
    LS.ite (LS.fst.comp LS.snd) (LS.snd.comp LS.snd)
      ((HypRecov.IMPL.FLOW.LS.snoc (enc := encNL)).comp ((LS.snd.comp LS.snd).prod LS.fst))
  have hl : LS (fun p : List (List ℕ) × List ℕ => p.1) (encPair (encList encNL) encNL)
      (encList encNL) := LS.fst
  have hi : LS (fun p : List (List ℕ) × List ℕ => ((p.2, false, []) : List ℕ × Bool × List (List ℕ)))
      (encPair (encList encNL) encNL) encOI := LS.snd.prod (LS.const (false, []))
  have h := LS.foldl (encA := encNL) (encL := encList encNL) hl hi oiStep_ls ⟨4, fun p i _ => by
    obtain ⟨ins, res, h1, h2⟩ := foldl_oiStep_shape p.2 (p.1.take i) []
    rw [h1]
    have h3 : (encList encNL res).length ≤ (encList encNL p.1).length + 2 * (encNL p.2).length + 1 := by
      have h4 := length_encList_take_le encNL p.1 i
      rcases h2 with rfl | h2
      · omega
      · rw [length_encList_perm encNL h2, encList_cons, List.length_append, length_frame]
        omega
    simp only [length_encPair, encBool_apply, List.length_singleton, List.nil_append] at *
    omega⟩
  refine (hfin.comp h).congr fun p => ?_
  show oiFin (p.1.foldl oiStep (p.2, false, [])) = _
  rw [foldl_oiStep]; simp
theorem insertionSort_eq (l : List (List ℕ)) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun acc a => acc.orderedInsert (· ≤ ·) a) [] := by
  rw [List.insertionSort, List.foldl_reverse]
theorem foldl_orderedInsert_perm : ∀ (m acc : List (List ℕ)),
    (m.foldl (fun acc a => acc.orderedInsert (· ≤ ·) a) acc).Perm (m.reverse ++ acc)
  | [], acc => by simp
  | a :: m, acc => by
    rw [List.foldl_cons]
    refine (foldl_orderedInsert_perm m _).trans ?_
    rw [List.reverse_cons, List.append_assoc]
    exact (List.perm_orderedInsert _ a acc).append_left _
theorem insertionSort_ls : LS (fun l : List (List ℕ) => l.insertionSort (· ≤ ·)) (encList encNL)
    (encList encNL) := by
  have hl : LS (fun l : List (List ℕ) => l.reverse) (encList encNL) (encList encNL) :=
    HypRecov.IMPL.LS.reverse
  have h := LS.foldl (encA := encNL) (encL := encList encNL) (encB := encList encNL)
    (step := fun acc a => acc.orderedInsert (· ≤ ·) a) hl (LS.const []) orderedInsert_ls
    ⟨1, fun l i _ => by
      have h1 := length_encList_perm encNL (foldl_orderedInsert_perm (l.reverse.take i) [])
      have h2 := length_encList_take_le encNL l.reverse i
      have h3 := length_encList_reverse (enc := encNL) l
      have h4 := length_encList_reverse (enc := encNL) (l.reverse.take i)
      simp only [List.append_nil] at h1
      omega⟩
  exact h.congr fun l => (insertionSort_eq l).symm
end HypRecov.IMPL.K2

end
section
namespace HypRecov.IMPL.SYN
open HypRecov.MEAS HypRecov.ORC HypRecov.SYN HypRecov.GF
theorem map_val_toFinL (n : ℕ) (A : List ℕ) : (toFinL n A).map Fin.val = A.filter (· < n) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold toFinL at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    by_cases h : a < n
    · simp [h, ih]
    · simp [h, ih]
theorem oddValN_map {α β : Type} (p r q : ℕ) (g : α → β) (fv : List β → ℕ) (l : List α) :
    oddValN p r q fv (l.map g) = oddValN p r q (fun C => fv (C.map g)) l := by
  unfold oddValN oddTerm mobN
  rw [List.sublists'_map, List.map_map]
  congr 2
  refine List.map_congr_left fun B _ => ?_
  simp only [Function.comp_def, List.length_map, List.sublists'_map, List.map_map]
def synBit (n r v j t : ℕ) (C : List ℕ) : Bool := ((gLD n r).fcValL r v j C).1.getD t false
theorem synG_eq (n r k v j t : ℕ) (A : List ℕ) :
    synG n r k v j t A =
      if t < Fd n r then liftValN r (qv r k) (synBit n r v j t) (A.filter (· < n)) else 0 := by
  unfold synG
  split_ifs with ht
  · rw [gLiftL_val, ← map_val_toFinL, liftValN_map]
    congr 1
    funext C
    unfold synBit fcF iotaG
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hb : ((gLD n r).fcValL r v j (C.map Fin.val)).1.getD t false = true <;> simp [hb]
  · rfl
def verVal (p n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (C : List ℕ) : ℕ :=
  (VER.PvL (thP p n r k Tq ρ) n (qv r k) v C).val
theorem verGP_eq (p : ℕ) [Fact p.Prime] (n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (A : List ℕ) :
    verGP p n r k Tq ρ v A = oddValN p r (qv r k) (verVal p n r k Tq ρ v) (A.filter (· < n)) := by
  unfold verGP
  rw [gOddL_val, ← map_val_toFinL, oddValN_map]
  rfl
end HypRecov.IMPL.SYN

end


