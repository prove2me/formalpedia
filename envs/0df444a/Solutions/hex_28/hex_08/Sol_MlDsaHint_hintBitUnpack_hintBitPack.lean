-- Prove2me | solution 1 for MlDsaHint.hintBitUnpack_hintBitPack
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T03:08:37.68818+00:00
-- url     : https://prove2.me/submissions/967c557c-c240-42e3-8017-74857a3432be

import Mathlib
import Definitions.hex_ab.hex_57.Def_MlDsaHint

open MlDsaHint

private theorem packRows_snd_length (h : List (Finset (Fin 256))) (n : ℕ) :
    (packRows h n).2.length = h.length := by
  induction h generalizing n with
  | nil => simp [packRows]
  | cons s t ih => simp [packRows, ih]

private theorem packRows_fst_length (h : List (Finset (Fin 256))) (n : ℕ) :
    (packRows h n).1.length = (h.map Finset.card).sum := by
  induction h generalizing n with
  | nil => simp [packRows]
  | cons s t ih => simp [packRows, ih, Finset.length_sort]

private theorem readRow_of_sorted (y : List (Fin 256)) (first : ℕ) :
    ∀ (l : List (Fin 256)) (idx : ℕ), l.Pairwise (· < ·) → first ≤ idx →
      (∀ m (hm : m < l.length), y.getD (idx + m) 0 = l[m]) →
      (first < idx → ∀ (hne : l ≠ []), y.getD (idx - 1) 0 < l[0]'(List.length_pos_iff.2 hne)) →
      readRow y first idx (idx + l.length) = some l := by
  intro l
  induction l with
  | nil =>
    intro idx _ _ _ _
    rw [readRow, if_neg (by simp)]
  | cons a t ih =>
    intro idx hs hf hy hb
    rw [readRow, if_pos (by simp)]
    have h0 : y.getD idx 0 = a := by
      have := hy 0 (Nat.succ_pos _)
      rw [add_zero] at this
      exact this
    have hnc : ¬ (first < idx ∧ y.getD (idx - 1) 0 ≥ y.getD idx 0) := by
      rintro ⟨h1, h2⟩
      have := hb h1 (by simp)
      simp only [List.getElem_cons_zero] at this
      rw [h0] at h2
      exact absurd h2 (not_le.2 this)
    rw [if_neg hnc]
    have hlen : idx + (a :: t).length = (idx + 1) + t.length := by simp; omega
    rw [hlen]
    have hs' := List.pairwise_cons.1 hs
    rw [ih (idx + 1) hs'.2 (by omega)]
    · simp only [Option.map_some, h0]
    · intro m hm
      have := hy (m + 1) (by simp; omega)
      rw [show idx + (m + 1) = idx + 1 + m by omega] at this
      simpa using this
    · intro _ hne
      have h1 : y.getD (idx + 1 - 1) 0 = a := by simpa using h0
      rw [h1]
      exact hs'.1 _ (List.getElem_mem _)

private theorem sort_toFinset_of_sorted (l : List (Fin 256)) (hl : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  (List.toFinset_sort (· ≤ ·) (hl.imp (fun h => ne_of_lt h))).2 (hl.imp (fun h => le_of_lt h))

private theorem unpack_pack (y : List (Fin 256)) (ω : ℕ) (hω : ω < 256) :
    ∀ (t : List (Finset (Fin 256))) (n i : ℕ),
      (∀ m, m < (packRows t n).1.length → y.getD (n + m) 0 = (packRows t n).1.getD m 0) →
      (∀ j, j < t.length → y.getD (ω + i + j) 0 = (packRows t n).2.getD j 0) →
      n + (packRows t n).1.length ≤ ω →
      unpackRows y ω t.length i n = some (t, n + (packRows t n).1.length) := by
  intro t
  induction t with
  | nil => intro n i _ _ _; simp [unpackRows, packRows]
  | cons s t ih =>
    intro n i hP hC hle
    have hsorted : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((s.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.1 (s.sort_nodup (· ≤ ·)))).imp
        (fun h => lt_of_le_of_ne h.1 h.2)
    have hfin : (s.sort (· ≤ ·)).toFinset = s := Finset.sort_toFinset s (· ≤ ·)
    generalize hl : s.sort (· ≤ ·) = l at hsorted hfin
    have hpack : packRows (s :: t) n = (l ++ (packRows t (n + l.length)).1,
        Fin.ofNat 256 (n + l.length) :: (packRows t (n + l.length)).2) := by
      simp [packRows, hl]
    have hlen1 : (packRows (s :: t) n).1.length = l.length + (packRows t (n + l.length)).1.length := by
      rw [hpack]; simp
    rw [hpack] at hP hC hle
    simp only [List.length_append] at hP hle
    have hc : (y.getD (ω + i) 0).val = n + l.length := by
      have := hC 0 (by simp)
      rw [add_zero] at this
      rw [this]
      simp only [List.getD_cons_zero, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [List.length_cons, unpackRows]
    try simp only
    rw [if_neg (by rw [hc]; omega)]
    have hrow : readRow y n n (y.getD (ω + i) 0).val = some l := by
      rw [hc]
      have := readRow_of_sorted y n l n hsorted le_rfl
        (fun m hm => by
          have := hP m (by omega)
          rw [this, List.getD_append _ _ _ _ hm, List.getD_eq_getElem _ _ hm])
        (fun h1 => absurd h1 (lt_irrefl _))
      exact this
    rw [hrow]
    try simp only
    have hrec := ih (n + l.length) (i + 1)
      (fun m hm => by
        have := hP (l.length + m) (by omega)
        rw [show n + (l.length + m) = n + l.length + m by omega,
          List.getD_append_right _ _ _ _ (by omega)] at this
        rw [this]
        congr 2
        omega)
      (fun j hj => by
        have := hC (j + 1) (by simp; omega)
        rw [show ω + i + (j + 1) = ω + (i + 1) + j by omega] at this
        rw [this]
        rfl)
      (by omega)
    rw [hc, hrec]
    rw [Option.map_some, hfin]
    have e : n + (l.length + (packRows t (n + l.length)).1.length) =
        n + l.length + (packRows t (n + l.length)).1.length := by omega
    simp only [hpack, List.length_append, e]

theorem solution (ω k : ℕ) (hω : ω < 256) (h : List (Finset (Fin 256))) (hk : h.length = k)
    (hw : (h.map Finset.card).sum ≤ ω) :
    hintBitUnpack ω k (hintBitPack ω h) = some h := by
  subst hk
  have hflat : (packRows h 0).1.length ≤ ω := by rw [packRows_fst_length]; exact hw
  have hy : hintBitPack ω h = (packRows h 0).1 ++ List.replicate (ω - (packRows h 0).1.length) 0 ++
      (packRows h 0).2 := rfl
  have hl : ((packRows h 0).1 ++ List.replicate (ω - (packRows h 0).1.length) 0).length = ω := by
    simp; omega
  have key := unpack_pack (hintBitPack ω h) ω hω h 0 0
    (fun m hm => by
      rw [hy, zero_add, List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ hm])
    (fun j hj => by
      rw [hy, add_zero, List.getD_append_right _ _ _ _ (by omega), hl]
      simp)
    (by omega)
  unfold hintBitUnpack
  rw [key]
  simp only
  rw [if_pos]
  rw [List.all_eq_true]
  intro n hn
  rw [List.mem_range'_1] at hn
  simp only [decide_eq_true_eq]
  rw [hy, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)]
  simp
