-- Prove2me | solution 1 for EqualPay.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:21:39.795202+00:00
-- url     : https://prove2.me/submissions/04b12a61-b7d5-464e-95b5-0a586a03e788

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

open EqualPay Finset

private lemma bound_length (k : ℕ) (w : ℕ → ℝ) (r b a d : ℕ)
    (h : (a,d) ∈ bucketBounds k w r b) : d - a ≤ ⌊1 / (2 * w a)⌋₊ := by
  induction r generalizing b with
  | zero => simp [bucketBounds] at h
  | succ r ih =>
    rw [bucketBounds] at h
    split at h
    · rcases List.mem_cons.mp h with he | ht
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        omega
      · exact ih _ ht
    · simp at h

private lemma pay_bound {n : ℕ} {ord : List (Fin n)} {α : Fin n → ℝ}
    (hs : ord.Pairwise fun i j => α j ≤ α i) (a d : ℕ) {i : Fin n}
    (hi : i ∈ posAgents ord a d) : α i ≤ posPay ord α a := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hi)
  simp only [List.length_take, List.length_drop] at hj
  rw [List.getElem_take, List.getElem_drop]
  have ha : a - 1 < ord.length := by omega
  unfold posPay
  rw [List.getElem?_eq_getElem ha]
  simp only [Option.map_some, Option.getD_some]
  by_cases h : j = 0
  · subst j
    simp
  · exact List.pairwise_iff_getElem.mp hs (a - 1) (a - 1 + j) ha (by omega) (by omega)

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.IsValid)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg3Trace n) (htr : IsAlg3Run I αs Ss tr) (hline : tr.large = none) :
    IsEqualPay tr.out ∧ ∑ i, tr.out i ≤ 3 / 4 := by
  unfold IsAlg3Run at htr
  rw [hline] at htr
  obtain ⟨_, ⟨_, ho, hs⟩, hb, _, hout⟩ := htr
  rw [hout]
  constructor
  · intro i j hi hj
    by_cases h : i ∈ tr.B <;> by_cases g : j ∈ tr.B <;> simp [alphaEq, h, g] at hi hj ⊢
  let N := smallAgents I αs Ss
  let X := N.filter fun i => αs i < 1 / (2 * (n : ℝ))
  let k := (N \ X).card
  let w := posPay tr.ord αs
  let bounds := bucketBounds k w (k + 1) 0
  have casesB : tr.B = X ∨ (∃ p ∈ bounds, posAgents tr.ord p.1 p.2 = tr.B) ∨
      (∃ p ∈ bounds, primeBucket tr.ord k p.2 = tr.B) := by
    simpa only [bucketsOf, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      N, X, k, bounds, w] using hb
  have hpay : (tr.B.card : ℝ) * maxOn αs tr.B ≤ 1 / 2 := by
    by_cases hb' : tr.B.Nonempty
    · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' hb' αs
      rw [EqualPay.maxOn, dif_pos hb', he]
      have hpos := (hαs i).1
      rcases casesB with hx | ⟨⟨a,d⟩, hp, heq⟩ | ⟨⟨a,d⟩, _, heq⟩
      · rw [hx] at hi ⊢
        have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
        have hcard : (X.card : ℝ) ≤ n := by exact_mod_cast (show X.card ≤ n by simpa using card_le_univ X)
        have hv := (mem_filter.mp hi).2
        rw [lt_div_iff₀ (by positivity)] at hv
        linarith [mul_le_mul_of_nonneg_right hcard hpos]
      · change posAgents tr.ord a d = tr.B at heq
        rw [← heq] at hi ⊢
        have hw : αs i ≤ w a := pay_bound hs a d hi
        by_cases hz : αs i = 0
        · simp [hz]
        have hw' : 0 < w a := lt_of_lt_of_le (hpos.lt_of_ne (Ne.symm hz)) hw
        have hlen : (posAgents tr.ord a d).card ≤ ⌊1 / (2 * w a)⌋₊ := by
          refine le_trans (List.toFinset_card_le ((tr.ord.drop (a - 1)).take (d - a))) ?_
          rw [List.length_take]
          exact (min_le_left _ _).trans (bound_length k w _ _ a d hp)
        have hc : ((posAgents tr.ord a d).card : ℝ) ≤ 1 / (2 * w a) :=
          (Nat.cast_le.mpr hlen).trans (Nat.floor_le (by positivity))
        rw [le_div_iff₀ (by positivity)] at hc
        linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) (posAgents tr.ord a d).card)]
      · change primeBucket tr.ord k d = tr.B at heq
        rw [← heq] at hi ⊢
        unfold primeBucket at hi ⊢
        split at hi <;> rename_i hd
        · rw [if_pos hd]
          have hmem := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hi))
          have hsmall : i ∈ smallAgents I αs Ss := ho ▸ List.mem_toFinset.mpr hmem
          have hp := le_of_not_gt (mem_filter.mp hsmall).2
          have hcard : (((tr.ord.drop (d - 1)).take 1).toFinset.card : ℝ) ≤ 1 := by
            exact_mod_cast ((List.toFinset_card_le ((tr.ord.drop (d - 1)).take 1)).trans
              (List.length_take_le 1 (tr.ord.drop (d - 1))))
          linarith [mul_le_mul_of_nonneg_right hcard hpos]
        · simp at hi
    · simp [EqualPay.maxOn, hb']
  unfold alphaEq
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  linarith
