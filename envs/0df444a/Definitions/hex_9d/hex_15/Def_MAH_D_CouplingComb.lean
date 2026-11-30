-- Prove2me | Definitions.hex_9d.hex_15.Def_MAH_D_CouplingComb
-- name    : MAH_D_CouplingComb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T10:58:06.675493+00:00
-- url     : https://prove2.me/theorems/9d15de30-49b2-4b6d-a9c4-5972b32eb127
-- title:
--   Supporting development: CouplingComb
-- statement:
--   Supporting development `CouplingComb` for the formalization of Hoza, *Multi-Access Randomness Saves Space, Even for Halting Algorithms* (STOC 2027 submission #92): definitions together with their verified lemmas, packaged as one sorry-free module so that the main proofs stay within the verification time limit.
--
--   Combinatorics of hyperrulers used for the tape/ideal coupling: inside a `(ℓ + 1, b)`-hyperruler
--   the `(v + 1)`-th entry `ℓ + 1` (for `v + 2 ≤ b`) exists and is followed by an `(ℓ, b)`-hyperruler
--   up to the next entry larger than `ℓ`.
--
--   **Formalization Note** This module is infrastructure (register and tree programs, their compilation to the three-tape machine of Definition 2.1, and the probabilistic analysis of the random-tape stack of §5.2); it contains no unproved statements.
-- source:
--   Hoza, STOC 2027 submission #92, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf

import Mathlib
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

/-! Combinatorics of hyperrulers used for the tape/ideal coupling: inside a `(ℓ + 1, b)`-hyperruler
the `(v + 1)`-th entry `ℓ + 1` (for `v + 2 ≤ b`) exists and is followed by an `(ℓ, b)`-hyperruler
up to the next entry larger than `ℓ`. -/

namespace MultiAccessLogspace.Halting.Coupling

open MultiAccessLogspace.Halting

lemma forall_mem_intercalate {P : ℕ → Prop} (s : ℕ) (hs : P s) :
    ∀ (bs : List (List ℕ)), (∀ B ∈ bs, ∀ a ∈ B, P a) → ∀ a ∈ List.intercalate [s] bs, P a
  | [], _ => by simp
  | [B], h => by simpa using h B (by simp)
  | B :: B' :: bs, h => by
    rw [List.intercalate_cons_cons]
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | ha
    · exact h B (by simp) a ha
    · exact ha ▸ hs
    · exact forall_mem_intercalate s hs (B' :: bs) (fun C hC => h C (by simp [hC])) a ha

lemma hyper_le {b : ℕ} : ∀ (d : ℕ) (L : List ℕ), IsHyperruler b d L → ∀ a ∈ L, a ≤ d
  | 0, L, h => fun a ha => by simp [IsHyperruler] at h; simp [h a ha]
  | d + 1, L, h => by
    obtain ⟨bs, z, -, hbs, hz, rfl⟩ := h
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact forall_mem_intercalate (P := fun a => a ≤ d + 1) (d + 1) le_rfl bs
        (fun B hB a ha => (hyper_le d B (hbs B hB) a ha).trans (Nat.le_succ d)) a ha
    · exact hz a ha

lemma hyper_append {b : ℕ} : ∀ (d : ℕ) (L z : List ℕ), IsHyperruler b d L → (∀ a ∈ z, a ≤ d) →
    IsHyperruler b d (L ++ z)
  | 0, L, z, h, hz => by
    simp only [IsHyperruler] at h ⊢
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact h a ha
    · exact Nat.le_zero.1 (hz a ha)
  | d + 1, L, z, h, hz => by
    obtain ⟨bs, z0, hlen, hbs, hz0, rfl⟩ := h
    refine ⟨bs, z0 ++ z, hlen, hbs, ?_, by simp⟩
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hz0 a ha
    · exact hz a ha

lemma takeWhile_hyper {b ℓ : ℕ} (B : List ℕ) (hB : IsHyperruler b ℓ B) (rest : List (List ℕ))
    (z : List ℕ) (hz : ∀ a ∈ z, a ≤ ℓ + 1) :
    IsHyperruler b ℓ ((List.intercalate [ℓ + 1] (B :: rest) ++ z).takeWhile
      (fun a => decide (a ≤ ℓ))) := by
  have hBle := hyper_le ℓ B hB
  cases rest with
  | nil =>
    rw [List.intercalate_singleton, List.takeWhile_append_of_pos (by simpa using hBle)]
    exact hyper_append ℓ B _ hB (fun a ha => by simpa using List.mem_takeWhile_imp ha)
  | cons B' rest =>
    rw [List.intercalate_cons_cons, List.append_assoc, List.append_assoc,
      List.takeWhile_append_of_pos (by simpa using hBle)]
    simp only [List.singleton_append, List.cons_append]
    rw [List.takeWhile_cons_of_neg (by simp), List.append_nil]
    exact hB

lemma hyper_split_blocks {b ℓ : ℕ} :
    ∀ (v : ℕ) (bs : List (List ℕ)) (z : List ℕ), v + 2 ≤ bs.length →
      (∀ B ∈ bs, IsHyperruler b ℓ B) → (∀ a ∈ z, a ≤ ℓ + 1) →
      ∃ A C, List.intercalate [ℓ + 1] bs ++ z = A ++ (ℓ + 1) :: C ∧ A.count (ℓ + 1) = v ∧
        IsHyperruler b ℓ (C.takeWhile (fun a => decide (a ≤ ℓ)))
  | 0, B0 :: B1 :: rest, z, _, hbs, hz => by
    refine ⟨B0, List.intercalate [ℓ + 1] (B1 :: rest) ++ z, ?_, ?_, ?_⟩
    · rw [List.intercalate_cons_cons]; simp
    · have := hyper_le ℓ B0 (hbs B0 (by simp))
      rw [List.count_eq_zero]
      intro h; have := this _ h; omega
    · exact takeWhile_hyper B1 (hbs B1 (by simp)) rest z hz
  | v + 1, B0 :: B1 :: rest, z, hlen, hbs, hz => by
    obtain ⟨A, C, hAC, hcount, hT⟩ := hyper_split_blocks v (B1 :: rest) z
      (by simp at hlen ⊢; omega) (fun B hB => hbs B (by simp_all)) hz
    refine ⟨B0 ++ (ℓ + 1) :: A, C, ?_, ?_, hT⟩
    · rw [List.intercalate_cons_cons, List.append_assoc, List.append_assoc, hAC]; simp
    · have := hyper_le ℓ B0 (hbs B0 (by simp))
      have h0 : B0.count (ℓ + 1) = 0 := by
        rw [List.count_eq_zero]; intro h; have := this _ h; omega
      simp [List.count_append, h0, hcount, List.count_cons]
  | 0, [], _, h, _, _ => by simp at h
  | 0, [_], _, h, _, _ => by simp at h
  | _ + 1, [], _, h, _, _ => by simp at h
  | _ + 1, [_], _, h, _, _ => by simp at h

/-- The key list lemma. -/
lemma hyper_split {b ℓ v : ℕ} (L : List ℕ) (hL : IsHyperruler b (ℓ + 1) L) (hv : v + 2 ≤ b) :
    ∃ A C, L = A ++ (ℓ + 1) :: C ∧ A.count (ℓ + 1) = v ∧
      IsHyperruler b ℓ (C.takeWhile (fun a => decide (a ≤ ℓ))) := by
  obtain ⟨bs, z, hlen, hbs, hz, rfl⟩ := hL
  exact hyper_split_blocks v bs z (by omega) hbs hz

/-! ### Segments of a sequence -/

/-- The segment `w a, w (a + 1), …, w (a + n - 1)`. -/
def seg (w : ℕ → ℕ) (a n : ℕ) : List ℕ := (List.range n).map fun i => w (i + a)

@[simp] lemma length_seg (w : ℕ → ℕ) (a n : ℕ) : (seg w a n).length = n := by simp [seg]

lemma seg_succ (w : ℕ → ℕ) (a n : ℕ) : seg w a (n + 1) = seg w a n ++ [w (n + a)] := by
  simp [seg, List.range_succ]

lemma seg_add (w : ℕ → ℕ) (a n k : ℕ) : seg w a (n + k) = seg w a n ++ seg w (a + n) k := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

lemma seg_succ_left (w : ℕ → ℕ) (a n : ℕ) : seg w a (n + 1) = w a :: seg w (a + 1) n := by
  rw [Nat.add_comm n 1, seg_add]
  simp [seg]

lemma mem_seg {w : ℕ → ℕ} {a n x : ℕ} : x ∈ seg w a n ↔ ∃ i < n, w (i + a) = x := by
  simp [seg]

lemma card_filter_Ioc_eq_count (w : ℕ → ℕ) (a ℓ : ℕ) :
    ∀ n, ((Finset.Ioc a (a + n)).filter fun i => w i = ℓ).card = (seg w (a + 1) n).count ℓ
  | 0 => by simp [seg]
  | n + 1 => by
    have hU : Finset.Ioc a (a + (n + 1)) = Finset.Ioc a (a + n) ∪ Finset.Ioc (a + n) (a + n + 1) :=
      (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
    have hD : Disjoint (Finset.Ioc a (a + n)) (Finset.Ioc (a + n) (a + n + 1)) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    rw [hU, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hD),
      card_filter_Ioc_eq_count w a ℓ n, seg_succ, List.count_append, Nat.Ioc_succ_singleton]
    have e : n + (a + 1) = a + n + 1 := by omega
    rw [e]
    by_cases h : w (a + n + 1) = ℓ
    · simp [Finset.filter_singleton, h]
    · simp [Finset.filter_singleton, h]

/-- The invariant of a node interval `(p, e)` at level `ℓ`. -/
def IV (b : ℕ) (w : ℕ → ℕ) (ℓ p e : ℕ) : Prop :=
  p < e ∧ ℓ < w e ∧ (∀ i, p < i → i < e → w i ≤ ℓ) ∧ IsHyperruler b ℓ (seg w (p + 1) (e - p - 1))

/-- The key positional lemma: inside an interval at level `ℓ + 1`, the `(v + 1)`-th entry of value
`ℓ + 1` exists and its own interval satisfies the invariant at level `ℓ`. -/
lemma IV.step {b : ℕ} {w : ℕ → ℕ} {ℓ p e : ℕ} (h : IV b w (ℓ + 1) p e) {v : ℕ} (hv : v + 2 ≤ b) :
    ∃ q e', p < q ∧ q < e' ∧ e' ≤ e ∧ w q = ℓ + 1 ∧
      ((Finset.Ioc p q).filter fun i => w i = ℓ + 1).card = v + 1 ∧ IV b w ℓ q e' := by
  obtain ⟨hpe, hwe, hle, hH⟩ := h
  obtain ⟨A, C, hAC, hcount, hT⟩ := hyper_split _ hH hv
  set n := e - p - 1 with hn
  set j := A.length with hj
  have hlenL : n = j + 1 + C.length := by
    have := congrArg List.length hAC; simp at this; omega
  have hsplit : seg w (p + 1) n = seg w (p + 1) j ++ seg w (p + 1 + j) (C.length + 1) := by
    rw [← seg_add]; congr 1; omega
  rw [hsplit, seg_succ_left] at hAC
  obtain ⟨hA, hxC⟩ := List.append_inj hAC (by simp [hj])
  simp only [List.cons.injEq] at hxC
  obtain ⟨hwq, hC⟩ := hxC
  set q := p + 1 + j with hq
  -- the takeWhile part
  set T := C.takeWhile (fun a => decide (a ≤ ℓ)) with hTdef
  set Dr := C.dropWhile (fun a => decide (a ≤ ℓ)) with hDr
  have hTD : T ++ Dr = C := List.takeWhile_append_dropWhile
  set k := T.length with hk
  have hCk : C.length = k + Dr.length := by rw [← hTD]; simp [hk]
  have hsplit2 : T ++ Dr = seg w (q + 1) k ++ seg w (q + 1 + k) Dr.length := by
    rw [hTD, ← seg_add, ← hCk, hC]
  obtain ⟨hT', hDr'⟩ := List.append_inj hsplit2 (by simp [hk])
  refine ⟨q, q + 1 + k, by omega, by omega, by omega, hwq, ?_, ?_⟩
  · have : q = p + (j + 1) := by omega
    rw [this, card_filter_Ioc_eq_count, seg_succ, hA, List.count_append, hcount]
    have : j + (p + 1) = q := by omega
    rw [this, hwq]; simp
  · refine ⟨by omega, ?_, ?_, ?_⟩
    · -- the entry after the interval exceeds `ℓ`
      by_cases hD0 : Dr = []
      · have : q + 1 + k = e := by
          have : Dr.length = 0 := by simp [hD0]
          omega
        rw [this]; omega
      · have hhead := List.head_dropWhile_not (fun a => decide (a ≤ ℓ)) (l := C) hD0
        have hDr2 : Dr = seg w (q + 1 + k) Dr.length := hDr'
        obtain ⟨m, hm⟩ : ∃ m, Dr.length = m + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by simpa [List.length_eq_zero_iff] using hD0)
        have hhd : Dr.head hD0 = w (q + 1 + k) := by
          have e2 : Dr = w (q + 1 + k) :: seg w (q + 1 + k + 1) m := by
            rw [hDr2, hm, seg_succ_left]
          simp [e2]
        simp only [← hDr, hhd, decide_eq_false_iff_not, not_le] at hhead
        exact hhead
    · intro i hi1 hi2
      have : w i ∈ T := by
        rw [hT', mem_seg]; exact ⟨i - (q + 1), by omega, by congr 1; omega⟩
      simpa using List.mem_takeWhile_imp this
    · have : q + 1 + k - q - 1 = k := by omega
      rw [this, ← hT']
      exact hT

end MultiAccessLogspace.Halting.Coupling


