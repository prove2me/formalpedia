-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.major_slack
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:06:25.45353+00:00
-- url     : https://prove2.me/submissions/5a497389-d9ce-43e3-8a7c-3cbe69b6e204

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped ENNReal
open MeasureTheory Finset PositivityTheory.ThKEst

theorem exists_initial {q : ℕ} (P : Fin q → Prop) (hP : ∀ i i', i ≤ i' → P i' → P i) :
    ∃ k ≤ q, ∀ i, P i ↔ i.val < k := by
  classical
  have hex : ∃ k, ∀ h : k < q, ¬ P ⟨k, h⟩ := ⟨q, fun h => absurd h (lt_irrefl q)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun h => absurd h (lt_irrefl q), fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra h
    have h' : Nat.find hex ≤ i.val := not_lt.1 h
    exact Nat.find_spec hex (h'.trans_lt i.isLt) (hP _ i h' hi)
  · have := Nat.find_min hex hi
    push Not at this
    exact this.2

theorem solution {q : ℕ} {s t : Fin q → ℝ} (hs : s ∈ Cone q) (ht : t ∈ Cone q) {δ : ℝ}
    (h : ∀ i ≤ q, psum s i ≤ psum t i + δ) :
    ∑ i, ∑ j, min (s i) (s j) - ∑ i, ∑ j, min (s i) (t j) ≤ ∑ j : Fin q, ((q : ℝ) - 1 - j.val) * t j + q * δ  := by
  classical
  have h1 : ∑ i, ∑ j, min (s i) (s j) - ∑ i, ∑ j, min (s i) (t j) ≤
      ∑ j, ∑ i, ((if t j < s i then s i else 0) - if t j < s i then t j else 0) := by
    rw [Finset.sum_comm (f := fun j i => (if t j < s i then s i else 0) - if t j < s i then t j else 0),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := min_le_left (s i) (s j)
    split_ifs with hij
    · rw [min_eq_right hij.le]; linarith
    · rw [min_eq_left (not_lt.1 hij)]; linarith
  have h2 : ∀ j, ∑ i, ((if t j < s i then s i else 0) - if t j < s i then t j else 0) ≤
      ∑ i, (if i < j then t i else 0) + δ := by
    intro j
    obtain ⟨k, hk, hP⟩ := exists_initial (fun i => t j < s i) fun i i' hi h' => h'.trans_le (hs.1 hi)
    have a1 := h k hk
    unfold psum at a1
    simp only [hP]
    rw [Finset.sum_sub_distrib]
    have a2 : ∑ i : Fin q, (if i.val < k then t i else 0) - ∑ i : Fin q, (if i.val < k then t j else 0) ≤
        ∑ i, (if i < j then t i else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := ht.2 i
      have := ht.2 j
      split_ifs with b1 b2 b2
      · linarith
      · linarith [ht.1 (not_lt.1 b2)]
      · linarith
      · linarith
    linarith
  refine h1.trans ((Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul,
      Nat.cast_sub (by have := i.isLt; omega), Nat.cast_sub (by have := i.isLt; omega)]
    simp
  · simp
