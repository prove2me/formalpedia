-- Prove2me | solution 1 for TwoOptAllExp.TSP.tourOf_isTour
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:14.176181+00:00
-- url     : https://prove2.me/submissions/017bc306-c257-40d3-9a8d-3cf85b6d72d1

import Mathlib
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

open Pt

section TourF

variable {n : ℕ} {s : Var → ℕ}

lemma tourF_mem_fixed {e : Sym2 Pt} (h : e ∈ fixedEdges n) : e ∈ stateEdges n s := by
  unfold stateEdges; simp [h]

lemma tourF_mem_F0 {e : Sym2 Pt} (h : e ∈ pairsF0 s) : e ∈ stateEdges n s := by
  unfold stateEdges; simp [h]

lemma tourF_mem_up {e : Sym2 Pt} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (h : e ∈ pairsUpper s i) :
    e ∈ stateEdges n s := by
  unfold stateEdges
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1]
  exact Or.inl (Or.inr ⟨i, ⟨hi1, by omega⟩, Or.inl h⟩)

lemma tourF_mem_lo {e : Sym2 Pt} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (h : e ∈ pairsLower s i) :
    e ∈ stateEdges n s := by
  unfold stateEdges
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1]
  exact Or.inl (Or.inr ⟨i, ⟨hi1, by omega⟩, Or.inr h⟩)

lemma tourF_mem_topX : s(C n, endX s n) ∈ stateEdges n s := by
  unfold stateEdges; simp

lemma tourF_mem_topY : s(C n, endY s n) ∈ stateEdges n s := by
  unfold stateEdges; simp

lemma tourF_fixed1 {i : ℕ} (hi : i < n) :
    s(A i, A'' i) ∈ fixedEdges n ∧ s(A'' i, A' i) ∈ fixedEdges n ∧
    s(B i, B'' i) ∈ fixedEdges n ∧ s(B'' i, B' i) ∈ fixedEdges n ∧
    s(C i, C'' i) ∈ fixedEdges n ∧ s(C'' i, C' i) ∈ fixedEdges n := by
  unfold fixedEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Or.inl ⟨i, hi, by simp⟩

lemma tourF_fixed2 {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    s(D i, D'' i) ∈ fixedEdges n ∧ s(D'' i, D' i) ∈ fixedEdges n := by
  unfold fixedEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1]
  refine ⟨?_, ?_⟩ <;> exact Or.inr ⟨i, ⟨hi1, by omega⟩, by simp⟩

lemma tourF_cases {e : Sym2 Pt} (h : e ∈ stateEdges n s) :
    e ∈ fixedEdges n ∨ e ∈ pairsF0 s ∨
    (∃ i, 1 ≤ i ∧ i < n ∧ (e ∈ pairsUpper s i ∨ e ∈ pairsLower s i)) ∨
    e = s(C n, endX s n) ∨ e = s(C n, endY s n) := by
  unfold stateEdges at h
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((h | h) | ⟨i, hi, h⟩) | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi.1, by omega, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma tourF_fixed_cases {e : Sym2 Pt} (h : e ∈ fixedEdges n) :
    (∃ i < n, e = s(A i, A'' i) ∨ e = s(A'' i, A' i) ∨ e = s(B i, B'' i) ∨ e = s(B'' i, B' i) ∨
      e = s(C i, C'' i) ∨ e = s(C'' i, C' i)) ∨
    (∃ i, 1 ≤ i ∧ i < n ∧ (e = s(D i, D'' i) ∨ e = s(D'' i, D' i))) := by
  unfold fixedEdges at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact Or.inl ⟨i, hi, h⟩
  · exact Or.inr ⟨i, hi.1, by omega, h⟩

end TourF



lemma tourF_wt_up {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) (hv : ValidStates n s)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) {e : Sym2 Pt} (he : e ∈ pairsUpper s i) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  have hD : s (.D i) < 3 := (hs (.D i)).1 ⟨hi1, hi2⟩
  have hvi := hv i hi1 hi2
  have hi' : i - 1 + 1 = i := by omega
  unfold pairsUpper at he
  rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h <;>
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    (try simp only [endX, endA]) <;> (try split_ifs) <;>
    simp_all [wtP, wtO] <;> (try split_ifs) <;> (try simp) <;> omega

lemma tourF_wt_lo {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) (hv : ValidStates n s)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) {e : Sym2 Pt} (he : e ∈ pairsLower s i) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  have hE : s (.E i) < 5 := (hs (.E i)).1 ⟨hi1, hi2⟩
  have hB1 : s (.B (i - 1)) < 2 := (hs (.B (i - 1))).1 (by show i - 1 < n; omega)
  have hvi := hv i hi1 hi2
  have h3 : s (.E i) ≠ 2 ∨ s (.B (i - 1)) ≠ 1 ∨ s (.B i) ≠ 0 := by
    by_contra hc; push Not at hc; exact hvi.2.2.1 hc.1 (by rw [hc.2.1, hc.2.2])
  have h4 : (s (.E i) ≠ 3 ∧ s (.E i) ≠ 4) ∨ s (.B i) = 1 := by
    by_cases h : s (.E i) = 3 ∨ s (.E i) = 4
    · exact Or.inr (hvi.2.2.2 h)
    · push Not at h; exact Or.inl h
  clear hvi
  have hi' : i - 1 + 1 = i := by omega
  unfold pairsLower at he
  rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
    with h | h | h | h | h <;>
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    (try simp only [endY, endB]) <;> (try split_ifs) <;>
    simp [wtP, wtO, hi1, hi2, hi'] <;> (try split_ifs) <;> (try simp) <;> omega

lemma tourF_wt_F0 {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) {e : Sym2 Pt} (he : e ∈ pairsF0 s) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  unfold pairsF0 at he
  split_ifs at he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    (try simp only [endA, endB]) <;> (try split_ifs) <;>
    simp_all [wtP, wtO] <;> (try split_ifs) <;> (try simp) <;> omega

lemma tourF_wt_fixed {n : ℕ} {e : Sym2 Pt} (he : e ∈ fixedEdges n) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  unfold fixedEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    simp_all [wtP, wtO] <;> omega

lemma tourF_wt_top {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) :
    (wtP n (C n) (endX s n)).isSome ∧ (wtP n (C n) (endY s n)).isSome := by
  have hn' : n - 1 + 1 = n := by omega
  constructor <;> (try simp only [endY, endX]) <;> (try split_ifs) <;>
    simp_all [wtP, wtO] <;> (try split_ifs) <;> (try simp) <;> omega



section
variable {n : ℕ} {s : Var → ℕ}

lemma tourF_endA_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endA s i, q) ∈ stateEdges n s ∧ q ∉ ifaceA i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · by_cases hc : s .C0 = 0
    · refine ⟨C 0, tourF_mem_F0 ?_, by simp [ifaceA]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
    · refine ⟨C' 0, tourF_mem_F0 ?_, by simp [ifaceA]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
  · have hD : s (.D i) < 3 := (hs (.D i)).1 ⟨hi0, hi⟩
    rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h
    · refine ⟨endX s i, tourF_mem_up hi0 hi ?_, ?_⟩
      · simp [pairsUpper, h, Sym2.eq_swap]
      · simp only [endX, ifaceA]; split_ifs <;> simp <;> omega
    · refine ⟨D i, tourF_mem_up hi0 hi ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]
    · refine ⟨C' i, tourF_mem_up hi0 hi ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]

lemma tourF_endX_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endX s (i + 1), q) ∈ stateEdges n s ∧ q ∉ ifaceA i := by
  rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
  · have hD : s (.D (i + 1)) < 3 := (hs (.D (i + 1))).1 ⟨by omega, hi1⟩
    rcases (show s (.D (i+1)) = 0 ∨ s (.D (i+1)) = 1 ∨ s (.D (i+1)) = 2 by omega) with h | h | h
    · refine ⟨endA s (i + 1), tourF_mem_up (by omega) hi1 ?_, ?_⟩
      · simp [pairsUpper, h]
      · simp only [endA, ifaceA]; split_ifs <;> simp
    · refine ⟨C' (i + 1), tourF_mem_up (by omega) hi1 ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]
    · refine ⟨D (i + 1), tourF_mem_up (by omega) hi1 ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]
  · have : i + 1 = n := by omega
    subst this
    exact ⟨C (i + 1), by rw [Sym2.eq_swap]; exact tourF_mem_topX, by simp [ifaceA]⟩

lemma tourF_endB_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endB s i, q) ∈ stateEdges n s ∧ q ∉ ifaceB i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · by_cases hc : s .C0 = 0
    · refine ⟨C' 0, tourF_mem_F0 ?_, by simp [ifaceB]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
    · refine ⟨C 0, tourF_mem_F0 ?_, by simp [ifaceB]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
  · have hE : s (.E i) < 5 := (hs (.E i)).1 ⟨hi0, hi⟩
    rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
      with h | h | h | h | h
    · refine ⟨E i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨E i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨endY s i, tourF_mem_lo hi0 hi ?_, ?_⟩
      · simp [pairsLower, h, Sym2.eq_swap]
      · simp only [endY, ifaceB]; split_ifs <;> simp <;> omega
    · refine ⟨D' i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨C i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]

lemma tourF_endY_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endY s (i + 1), q) ∈ stateEdges n s ∧ q ∉ ifaceB i := by
  rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
  · have hE : s (.E (i + 1)) < 5 := (hs (.E (i + 1))).1 ⟨by omega, hi1⟩
    rcases (show s (.E (i+1)) = 0 ∨ s (.E (i+1)) = 1 ∨ s (.E (i+1)) = 2 ∨ s (.E (i+1)) = 3 ∨
      s (.E (i+1)) = 4 by omega) with h | h | h | h | h
    · refine ⟨C (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨D' (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨endB s (i + 1), tourF_mem_lo (by omega) hi1 ?_, ?_⟩
      · simp [pairsLower, h]
      · simp only [endB, ifaceB]; split_ifs <;> simp
    · refine ⟨E (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨E (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
  · have : i + 1 = n := by omega
    subst this
    exact ⟨C (i + 1), by rw [Sym2.eq_swap]; exact tourF_mem_topY, by simp [ifaceB]⟩

end

lemma tourF_two {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s) (p : Pt)
    (hp : IsVertex n p = true) :
    ∃ q1 q2, q1 ≠ q2 ∧ s(p, q1) ∈ stateEdges n s ∧ s(p, q2) ∈ stateEdges n s := by
  obtain ⟨k, i⟩ := p
  cases k <;> simp only [IsVertex, decide_eq_true_eq] at hp
  · -- A
    obtain ⟨h1, -, -, -, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hA : s (.A i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endA_partner hs hp
      rw [show endA s i = A i by simp [endA, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]), tourF_mem_fixed h1, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endX_partner hs hp
      rw [show endX s (i + 1) = A i by simp [endX, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]), tourF_mem_fixed h1, hq⟩
  · -- A2
    obtain ⟨h1, h2, -, -, -, -⟩ := tourF_fixed1 (n := n) hp
    exact ⟨A i, A' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- A1
    obtain ⟨-, h2, -, -, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hA : s (.A i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endX_partner hs hp
      rw [show endX s (i + 1) = A' i by simp [endX, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endA_partner hs hp
      rw [show endA s i = A' i by simp [endA, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
  · -- B
    obtain ⟨-, -, h1, -, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hB : s (.B i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endB_partner hs hp
      rw [show endB s i = B i by simp [endB, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]), tourF_mem_fixed h1, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endY_partner hs hp
      rw [show endY s (i + 1) = B i by simp [endY, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]), tourF_mem_fixed h1, hq⟩
  · -- B2
    obtain ⟨-, -, h1, h2, -, -⟩ := tourF_fixed1 (n := n) hp
    exact ⟨B i, B' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- B1
    obtain ⟨-, -, -, h2, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hB : s (.B i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endY_partner hs hp
      rw [show endY s (i + 1) = B' i by simp [endY, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endB_partner hs hp
      rw [show endB s i = B' i by simp [endB, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
  · -- C
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨-, -, -, -, h1, -⟩ := tourF_fixed1 (n := n) (i := 0) (by omega)
      by_cases hc : s .C0 = 0
      · refine ⟨C'' 0, endA s 0, ?_, tourF_mem_fixed h1, tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endA]; split_ifs <;> simp
      · refine ⟨C'' 0, endB s 0, ?_, tourF_mem_fixed h1, tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endB]; split_ifs <;> simp
    rcases Nat.lt_or_ge i n with hin | hin
    · obtain ⟨-, -, -, -, h1, -⟩ := tourF_fixed1 (n := n) hin
      have hE : s (.E i) < 5 := (hs (.E i)).1 ⟨hi0, hin⟩
      rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
        with h | h | h | h | h
      · refine ⟨C'' i, endY s i, ?_, tourF_mem_fixed h1, tourF_mem_lo hi0 hin (by simp [pairsLower, h])⟩
        simp only [endY]; split_ifs <;> simp
      · refine ⟨C'' i, E i, by simp, tourF_mem_fixed h1, tourF_mem_lo hi0 hin ?_⟩
        simp [pairsLower, h, Sym2.eq_swap]
      · refine ⟨C'' i, E i, by simp, tourF_mem_fixed h1, tourF_mem_lo hi0 hin ?_⟩
        simp [pairsLower, h, Sym2.eq_swap]
      · refine ⟨C'' i, E i, by simp, tourF_mem_fixed h1, tourF_mem_lo hi0 hin ?_⟩
        simp [pairsLower, h, Sym2.eq_swap]
      · refine ⟨C'' i, endB s i, ?_, tourF_mem_fixed h1, tourF_mem_lo hi0 hin (by simp [pairsLower, h])⟩
        simp only [endB]; split_ifs <;> simp
    · have : i = n := by omega
      subst this
      refine ⟨endX s i, endY s i, ?_, tourF_mem_topX, tourF_mem_topY⟩
      simp only [endX, endY]; split_ifs <;> simp
  · -- C2
    obtain ⟨-, -, -, -, h1, h2⟩ := tourF_fixed1 (n := n) hp
    exact ⟨C i, C' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- C1
    obtain ⟨-, -, -, -, -, h2⟩ := tourF_fixed1 (n := n) hp
    have h2' : s(C' i, C'' i) ∈ stateEdges n s := by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · by_cases hc : s .C0 = 0
      · refine ⟨C'' 0, endB s 0, ?_, h2', tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endB]; split_ifs <;> simp
      · refine ⟨C'' 0, endA s 0, ?_, h2', tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endA]; split_ifs <;> simp
    · have hD : s (.D i) < 3 := (hs (.D i)).1 ⟨hi0, hp⟩
      rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h
      · exact ⟨C'' i, D i, by simp, h2', tourF_mem_up hi0 hp (by simp [pairsUpper, h, Sym2.eq_swap])⟩
      · refine ⟨C'' i, endX s i, ?_, h2', tourF_mem_up hi0 hp (by simp [pairsUpper, h])⟩
        simp only [endX]; split_ifs <;> simp
      · refine ⟨C'' i, endA s i, ?_, h2', tourF_mem_up hi0 hp (by simp [pairsUpper, h])⟩
        simp only [endA]; split_ifs <;> simp
  · -- D
    obtain ⟨h1, -⟩ := tourF_fixed2 (n := n) hp.1 hp.2
    have hD : s (.D i) < 3 := (hs (.D i)).1 hp
    rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h
    · exact ⟨D'' i, C' i, by simp, tourF_mem_fixed h1,
        tourF_mem_up hp.1 hp.2 (by simp [pairsUpper, h])⟩
    · refine ⟨D'' i, endA s i, ?_, tourF_mem_fixed h1, tourF_mem_up hp.1 hp.2 (by simp [pairsUpper, h])⟩
      simp only [endA]; split_ifs <;> simp
    · refine ⟨D'' i, endX s i, ?_, tourF_mem_fixed h1, tourF_mem_up hp.1 hp.2 (by simp [pairsUpper, h])⟩
      simp only [endX]; split_ifs <;> simp
  · -- D2
    obtain ⟨h1, h2⟩ := tourF_fixed2 (n := n) hp.1 hp.2
    exact ⟨D i, D' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- D1
    obtain ⟨-, h2⟩ := tourF_fixed2 (n := n) hp.1 hp.2
    have h2' : s(D' i, D'' i) ∈ stateEdges n s := by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2
    have hE : s (.E i) < 5 := (hs (.E i)).1 hp
    rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
      with h | h | h | h | h
    · exact ⟨D'' i, E i, by simp, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h, Sym2.eq_swap])⟩
    · refine ⟨D'' i, endY s i, ?_, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endY]; split_ifs <;> simp
    · exact ⟨D'' i, E i, by simp, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h, Sym2.eq_swap])⟩
    · refine ⟨D'' i, endB s i, ?_, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endB]; split_ifs <;> simp
    · exact ⟨D'' i, E i, by simp, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h, Sym2.eq_swap])⟩
  · -- E
    have hE : s (.E i) < 5 := (hs (.E i)).1 hp
    rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
      with h | h | h | h | h
    · refine ⟨D' i, endB s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endB]; split_ifs <;> simp
    · refine ⟨C i, endB s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endB]; split_ifs <;> simp
    · exact ⟨C i, D' i, by simp, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
    · refine ⟨C i, endY s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endY]; split_ifs <;> simp
    · refine ⟨D' i, endY s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endY]; split_ifs <;> simp


lemma tourF_len_upper (s : Var → ℕ) (i : ℕ) : (pairsUpper s i).length = 2 := by
  unfold pairsUpper; split <;> rfl

lemma tourF_len_lower (s : Var → ℕ) (i : ℕ) : (pairsLower s i).length = 3 := by
  unfold pairsLower; split <;> rfl

lemma tourF_len_F0 (s : Var → ℕ) : (pairsF0 s).length = 2 := by
  unfold pairsF0; split_ifs <;> rfl

lemma tourF_card_le {n : ℕ} (hn : 1 ≤ n) (s : Var → ℕ) : (stateEdges n s).card ≤ 13 * n - 3 := by
  unfold stateEdges
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  simp [fixedEdges, List.length_flatMap, tourF_len_upper, tourF_len_lower, tourF_len_F0]
  omega

lemma tourF_handshake {V : Type} [Fintype V] [DecidableEq V] (H : Finset (Sym2 V))
    (hd : ∀ e ∈ H, ¬ e.IsDiag) :
    ∑ v, (H.filter (fun e => v ∈ e)).card = 2 * H.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hd _ he
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun v => v ∈ s(a, b))) = {a, b} := by
      ext v; simp
    rw [this, Finset.card_pair hab]; simp

lemma tourF_sub {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s) (hv : ValidStates n s) :
    ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have h1 : s(u.1, v.1) ∈ stateEdges n s := by rw [← raw_tourOf n hn s, mem_raw_mk]; exact he
    have hw : ∃ p q, s(u.1, v.1) = s(p, q) ∧ (wtP n p q).isSome := by
      rcases tourF_cases h1 with h | h | ⟨i, hi1, hi2, h | h⟩ | h | h
      · exact tourF_wt_fixed h
      · exact tourF_wt_F0 hn h
      · exact tourF_wt_up hs hv hi1 hi2 h
      · exact tourF_wt_lo hs hv hi1 hi2 h
      · exact ⟨_, _, h, (tourF_wt_top (s := s) hn).1⟩
      · exact ⟨_, _, h, (tourF_wt_top (s := s) hn).2⟩
    obtain ⟨p, q, hpq, hw⟩ := hw
    rw [SimpleGraph.mem_edgeSet, G_adj_iff n hn]
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hw
    · rw [h1, h2, wtP_comm]; exact hw

lemma tourF_deg {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s) (hv : ValidStates n s)
    (v : Vtx n) : ((tourOf n s).filter (fun e => v ∈ e)).card = 2 := by
  have hd : ∀ e ∈ tourOf n s, ¬ e.IsDiag := fun e he =>
    (G n).not_isDiag_of_mem_edgeSet (tourF_sub hn hs hv e he)
  have hge : ∀ w : Vtx n, 2 ≤ ((tourOf n s).filter (fun e => w ∈ e)).card := by
    intro w
    obtain ⟨q1, q2, hne, h1, h2⟩ := tourF_two hn hs w.1 (mem_vertices_iff.1 w.2)
    have hq1 : q1 ∈ vertices n := stateEdges_mem_vertices n hn s _ h1 q1 (Sym2.mem_mk_right _ _)
    have hq2 : q2 ∈ vertices n := stateEdges_mem_vertices n hn s _ h2 q2 (Sym2.mem_mk_right _ _)
    have m1 : s(w, ⟨q1, hq1⟩) ∈ tourOf n s := by
      rw [← mem_raw_mk, raw_tourOf n hn s]; exact h1
    have m2 : s(w, ⟨q2, hq2⟩) ∈ tourOf n s := by
      rw [← mem_raw_mk, raw_tourOf n hn s]; exact h2
    have hne' : s(w, (⟨q1, hq1⟩ : Vtx n)) ≠ s(w, ⟨q2, hq2⟩) := by
      intro h; rw [Sym2.congr_right] at h; exact hne (congrArg Subtype.val h)
    calc 2 = ({s(w, ⟨q1, hq1⟩), s(w, ⟨q2, hq2⟩)} : Finset (Sym2 (Vtx n))).card :=
          (Finset.card_pair hne').symm
      _ ≤ _ := by
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [m1, m2]
  have hsum := tourF_handshake (tourOf n s) hd
  have hcard : (tourOf n s).card ≤ Fintype.card (Vtx n) := by
    rw [← card_raw, raw_tourOf n hn s, card_Vtx n hn]; exact tourF_card_le hn s
  by_contra hne
  have hlt : ∑ _w : Vtx n, 2 < ∑ w : Vtx n, ((tourOf n s).filter (fun e => w ∈ e)).card :=
    Finset.sum_lt_sum (fun w _ => hge w) ⟨v, Finset.mem_univ _, lt_of_le_of_ne (hge v) (Ne.symm hne)⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega


/-- Reachability of a named point from the root `r` in the graph of `tourOf n s`. -/
def tourF_R (n : ℕ) (s : Var → ℕ) (r : Vtx n) (p : Pt) : Prop :=
  ∃ hp : p ∈ vertices n,
    (SimpleGraph.fromEdgeSet ((tourOf n s : Finset (Sym2 (Vtx n))) : Set (Sym2 (Vtx n)))).Reachable
      r ⟨p, hp⟩

lemma tourF_st {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n)
    (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) {r : Vtx n} {p q : Pt}
    (h : s(p, q) ∈ stateEdges n s) (hp : tourF_R n s r p) : tourF_R n s r q := by
  obtain ⟨hpv, hr⟩ := hp
  have hqv : q ∈ vertices n := stateEdges_mem_vertices n hn s _ h q (Sym2.mem_mk_right _ _)
  refine ⟨hqv, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
  have hm : s((⟨p, hpv⟩ : Vtx n), ⟨q, hqv⟩) ∈ tourOf n s := by
    rw [← mem_raw_mk, raw_tourOf n hn s]; exact h
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨hm, ((G n).mem_edgeSet.1 (hsub _ hm)).ne⟩

lemma tourF_layer {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s)
    (hv : ValidStates n s) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) {r : Vtx n} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < n)
    (ha : tourF_R n s r (endA s i)) (hb : tourF_R n s r (endB s i)) :
    tourF_R n s r (endX s i) ∧ tourF_R n s r (endY s i) ∧ tourF_R n s r (C' i) ∧
    tourF_R n s r (C'' i) ∧ tourF_R n s r (C i) ∧ tourF_R n s r (D i) ∧ tourF_R n s r (D'' i) ∧
    tourF_R n s r (D' i) ∧ tourF_R n s r (E i) := by
  have st : ∀ {p q : Pt}, s(p, q) ∈ stateEdges n s → tourF_R n s r p → tourF_R n s r q :=
    fun h hp => tourF_st hn hsub h hp
  have st' : ∀ {p q : Pt}, s(p, q) ∈ stateEdges n s → tourF_R n s r q → tourF_R n s r p :=
    fun h hp => tourF_st hn hsub (by rwa [Sym2.eq_swap]) hp
  have hu : ∀ e ∈ pairsUpper s i, e ∈ stateEdges n s := fun e he => tourF_mem_up hi1 hi2 he
  have hl : ∀ e ∈ pairsLower s i, e ∈ stateEdges n s := fun e he => tourF_mem_lo hi1 hi2 he
  obtain ⟨-, -, -, -, f1', f2'⟩ := tourF_fixed1 (n := n) hi2
  obtain ⟨f3', f4'⟩ := tourF_fixed2 (n := n) hi1 hi2
  have f1 := tourF_mem_fixed (s := s) f1'
  have f2 := tourF_mem_fixed (s := s) f2'
  have f3 := tourF_mem_fixed (s := s) f3'
  have f4 := tourF_mem_fixed (s := s) f4'
  have hD3 : s (.D i) < 3 := (hs (.D i)).1 ⟨hi1, hi2⟩
  have hE5 : s (.E i) < 5 := (hs (.E i)).1 ⟨hi1, hi2⟩
  have hvi := (hv i hi1 hi2).1
  rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with hD | hD | hD <;>
  rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
    with hE | hE | hE | hE | hE
  · -- D=0 E=0
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r4 := st' f4 r3
    have r5 := st' f3 r4
    have r6 := st (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st' f2 r6
    have r8 := st' f1 r7
    have r9 := st (hl s(C i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r6, r7, r8, r5, r4, r3, r2⟩
  · -- D=0 E=1
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r4 := st f1 r3
    have r5 := st f2 r4
    have r6 := st' (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st f3 r6
    have r8 := st f4 r7
    have r9 := st (hl s(D' i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r5, r4, r3, r6, r7, r8, r2⟩
  · simp [hD, hE] at hvi
  · -- D=0 E=3
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(D' i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f4 r2
    have r4 := st' f3 r3
    have r5 := st (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st' f2 r5
    have r7 := st' f1 r6
    have r8 := st' (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r7
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r5, r6, r7, r4, r3, r2, r8⟩
  · -- D=0 E=4
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(C i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f1 r2
    have r4 := st f2 r3
    have r5 := st' (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st f3 r5
    have r7 := st f4 r6
    have r8 := st' (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r7
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r4, r3, r2, r5, r6, r7, r8⟩
  · simp [hD, hE] at hvi
  · -- D=1 E=1
    have r1 := st' (hu s(D i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f3 r1
    have r4 := st f4 r3
    have r5 := st (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r6 := st (hl s(D' i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r7 := st f1 r5
    have r8 := st f2 r7
    have r9 := st (hu s(C' i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r6, r8, r7, r5, r1, r3, r4, r2⟩
  · -- D=1 E=2
    have r1 := st' (hu s(D i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(endY s i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f3 r1
    have r4 := st f4 r3
    have r5 := st' (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st f1 r6
    have r8 := st f2 r7
    have r9 := st (hu s(C' i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r2, r8, r7, r6, r1, r3, r4, r5⟩
  · simp [hD, hE] at hvi
  · -- D=1 E=4
    have r1 := st' (hu s(D i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(C i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f1 r2
    have r4 := st f2 r3
    have r5 := st f3 r1
    have r6 := st f4 r5
    have r7 := st (hu s(C' i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r8 := st' (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r6
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r7, r9, r4, r3, r2, r1, r5, r6, r8⟩
  · -- D=2 E=0
    have r1 := st' (hu s(C' i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f2 r1
    have r4 := st (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r5 := st' f1 r3
    have r6 := st' f4 r4
    have r7 := st (hl s(C i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r8 := st' f3 r6
    have r9 := st (hu s(D i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r7, r1, r3, r5, r8, r6, r4, r2⟩
  · simp [hD, hE] at hvi
  · -- D=2 E=2
    have r1 := st' (hu s(C' i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(endY s i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f2 r1
    have r4 := st' f1 r3
    have r5 := st' (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st' f4 r6
    have r8 := st' f3 r7
    have r9 := st (hu s(D i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r2, r1, r3, r4, r8, r7, r6, r5⟩
  · -- D=2 E=3
    have r1 := st' (hu s(C' i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(D' i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f2 r1
    have r4 := st' f4 r2
    have r5 := st' f1 r3
    have r6 := st' f3 r4
    have r7 := st (hu s(D i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r6
    have r8 := st' (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r7, r9, r1, r3, r5, r6, r4, r2, r8⟩
  · simp [hD, hE] at hvi


lemma tourF_ifA {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet)
    {r : Vtx n} {i : ℕ} (hi : i < n) (h : tourF_R n s r (endA s i) ∨ tourF_R n s r (endX s (i + 1))) :
    tourF_R n s r (A i) ∧ tourF_R n s r (A'' i) ∧ tourF_R n s r (A' i) := by
  obtain ⟨f1, f2, -, -, -, -⟩ := tourF_fixed1 (n := n) hi
  have g1 := tourF_mem_fixed (s := s) f1
  have g2 := tourF_mem_fixed (s := s) f2
  by_cases hA : s (.A i) = 0
  · have e1 : endA s i = A i := by simp [endA, hA]
    have e2 : endX s (i + 1) = A' i := by simp [endX, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
  · have e1 : endA s i = A' i := by simp [endA, hA]
    have e2 : endX s (i + 1) = A i := by simp [endX, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩

lemma tourF_ifB {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet)
    {r : Vtx n} {i : ℕ} (hi : i < n) (h : tourF_R n s r (endB s i) ∨ tourF_R n s r (endY s (i + 1))) :
    tourF_R n s r (B i) ∧ tourF_R n s r (B'' i) ∧ tourF_R n s r (B' i) := by
  obtain ⟨-, -, f1, f2, -, -⟩ := tourF_fixed1 (n := n) hi
  have g1 := tourF_mem_fixed (s := s) f1
  have g2 := tourF_mem_fixed (s := s) f2
  by_cases hA : s (.B i) = 0
  · have e1 : endB s i = B i := by simp [endB, hA]
    have e2 : endY s (i + 1) = B' i := by simp [endY, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
  · have e1 : endB s i = B' i := by simp [endB, hA]
    have e2 : endY s (i + 1) = B i := by simp [endY, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩

lemma tourF_endA_of {n : ℕ} {s : Var → ℕ} {r : Vtx n} {i : ℕ}
    (h1 : tourF_R n s r (A i)) (h2 : tourF_R n s r (A' i)) : tourF_R n s r (endA s i) := by
  simp only [endA]; split_ifs <;> assumption

lemma tourF_endB_of {n : ℕ} {s : Var → ℕ} {r : Vtx n} {i : ℕ}
    (h1 : tourF_R n s r (B i)) (h2 : tourF_R n s r (B' i)) : tourF_R n s r (endB s i) := by
  simp only [endB]; split_ifs <;> assumption

lemma tourF_ifaces {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s)
    (hv : ValidStates n s) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) (r : Vtx n)
    (hr : tourF_R n s r (C n)) :
    ∀ d, d < n → (tourF_R n s r (A (n - 1 - d)) ∧ tourF_R n s r (A'' (n - 1 - d)) ∧
      tourF_R n s r (A' (n - 1 - d))) ∧ (tourF_R n s r (B (n - 1 - d)) ∧
      tourF_R n s r (B'' (n - 1 - d)) ∧ tourF_R n s r (B' (n - 1 - d))) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hX : tourF_R n s r (endX s n) := tourF_st hn hsub tourF_mem_topX hr
    have hY : tourF_R n s r (endY s n) := tourF_st hn hsub tourF_mem_topY hr
    have hn' : n - 1 - 0 + 1 = n := by omega
    rw [show endX s n = endX s (n - 1 - 0 + 1) by rw [hn']] at hX
    rw [show endY s n = endY s (n - 1 - 0 + 1) by rw [hn']] at hY
    exact ⟨tourF_ifA hn hsub (by omega) (Or.inr hX), tourF_ifB hn hsub (by omega) (Or.inr hY)⟩
  | succ d ih =>
    intro hd
    obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := ih (by omega)
    obtain ⟨hX, hY, -⟩ := tourF_layer hn hs hv hsub (i := n - 1 - d) (by omega) (by omega)
      (tourF_endA_of a1 a3) (tourF_endB_of b1 b3)
    have he : n - 1 - (d + 1) + 1 = n - 1 - d := by omega
    rw [show endX s (n - 1 - d) = endX s (n - 1 - (d + 1) + 1) by rw [he]] at hX
    rw [show endY s (n - 1 - d) = endY s (n - 1 - (d + 1) + 1) by rw [he]] at hY
    exact ⟨tourF_ifA hn hsub (by omega) (Or.inr hX), tourF_ifB hn hsub (by omega) (Or.inr hY)⟩

lemma tourF_all {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s)
    (hv : ValidStates n s) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) (r : Vtx n)
    (hr : tourF_R n s r (C n)) (p : Pt) (hp : IsVertex n p = true) : tourF_R n s r p := by
  have hI : ∀ i, i < n → (tourF_R n s r (A i) ∧ tourF_R n s r (A'' i) ∧ tourF_R n s r (A' i)) ∧
      (tourF_R n s r (B i) ∧ tourF_R n s r (B'' i) ∧ tourF_R n s r (B' i)) := by
    intro i hi
    have := tourF_ifaces hn hs hv hsub r hr (n - 1 - i) (by omega)
    rwa [show n - 1 - (n - 1 - i) = i by omega] at this
  have hL : ∀ i, 1 ≤ i → i < n → tourF_R n s r (C' i) ∧ tourF_R n s r (C'' i) ∧
      tourF_R n s r (C i) ∧ tourF_R n s r (D i) ∧ tourF_R n s r (D'' i) ∧ tourF_R n s r (D' i) ∧
      tourF_R n s r (E i) := by
    intro i hi1 hi2
    obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := hI i hi2
    exact (tourF_layer hn hs hv hsub hi1 hi2 (tourF_endA_of a1 a3) (tourF_endB_of b1 b3)).2.2
  have h0 : tourF_R n s r (C 0) ∧ tourF_R n s r (C'' 0) ∧ tourF_R n s r (C' 0) := by
    obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := hI 0 (by omega)
    have ha := tourF_endA_of a1 a3
    have hb := tourF_endB_of b1 b3
    obtain ⟨-, -, -, -, f1, -⟩ := tourF_fixed1 (n := n) (i := 0) (by omega)
    have g1 := tourF_mem_fixed (s := s) f1
    by_cases hc : s .C0 = 0
    · have c0 := tourF_st hn hsub (q := C 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) ha
      have c1 := tourF_st hn hsub (q := C' 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) hb
      exact ⟨c0, tourF_st hn hsub g1 c0, c1⟩
    · have c0 := tourF_st hn hsub (q := C 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) hb
      have c1 := tourF_st hn hsub (q := C' 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) ha
      exact ⟨c0, tourF_st hn hsub g1 c0, c1⟩
  obtain ⟨k, i⟩ := p
  cases k <;> simp only [IsVertex, decide_eq_true_eq] at hp
  · exact (hI i hp).1.1
  · exact (hI i hp).1.2.1
  · exact (hI i hp).1.2.2
  · exact (hI i hp).2.1
  · exact (hI i hp).2.2.1
  · exact (hI i hp).2.2.2
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact h0.1
    rcases Nat.lt_or_ge i n with h2 | h2
    · exact (hL i h1 h2).2.2.1
    · rwa [show i = n by omega]
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact h0.2.1
    · exact (hL i h1 hp).2.1
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact h0.2.2
    · exact (hL i h1 hp).1
  · exact (hL i hp.1 hp.2).2.2.2.1
  · exact (hL i hp.1 hp.2).2.2.2.2.1
  · exact (hL i hp.1 hp.2).2.2.2.2.2.1
  · exact (hL i hp.1 hp.2).2.2.2.2.2.2

lemma tourF_Cn_mem (n : ℕ) : C n ∈ vertices n := by
  rw [mem_vertices_iff]; simp [IsVertex]

/-- A valid assignment determines a tour of `G_n`. -/
theorem tourOf_isTour (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : IsTourOf (G n) (tourOf n s) := by
  haveI : Nonempty (Vtx n) := ⟨⟨C n, tourF_Cn_mem n⟩⟩
  have hsub := tourF_sub hn hs hv
  refine isTourOf_of hsub (tourF_deg hn hs hv) ?_
  let r : Vtx n := ⟨C n, tourF_Cn_mem n⟩
  have hr : tourF_R n s r (C n) := ⟨tourF_Cn_mem n, SimpleGraph.Reachable.refl _⟩
  have hall : ∀ v : Vtx n, (SimpleGraph.fromEdgeSet
      ((tourOf n s : Finset (Sym2 (Vtx n))) : Set (Sym2 (Vtx n)))).Reachable r v := by
    intro v
    obtain ⟨_, h⟩ := tourF_all hn hs hv hsub r hr v.1 (mem_vertices_iff.1 v.2)
    exact h
  intro v w
  exact (hall v).symm.trans (hall w)

/-- The edge set determined by a valid assignment has `13 n - 3` edges. -/
theorem tourOf_card (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : (tourOf n s).card = 13 * n - 3 := by
  rw [(tourOf_isTour n hn s hs hv).card_eq, card_Vtx n hn]

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : IsTourOf (G n) (tourOf n s) := by
  apply TwoOptAllExp.TSP.tourOf_isTour <;> assumption
