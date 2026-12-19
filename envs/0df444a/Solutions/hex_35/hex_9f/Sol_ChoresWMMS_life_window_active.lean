-- Prove2me | solution 1 for ChoresWMMS.life_window_active
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:53:53.307464+00:00
-- url     : https://prove2.me/submissions/18fb18b8-7a0a-4e91-8946-2ea9a84882e6

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

open ChoresWMMS Finset

theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hV : I.Valid)
    (own : Fin m → Option (Fin n)) (a : Fin n) (hA : Antitone (I.v a)) (e : Fin m) :
    (I.v a e ≤ I.w a ↔ lastAbove I a (I.w a) < e.val + 1) ∧
    (I.cost a (bundleAfter own e.val a) < 3 * I.w a ↔ e.val + 1 ≤ exitRound I own a) ∧
    (a ∈ activeSet I own e ↔
      lastAbove I a (I.w a) < e.val + 1 ∧ e.val + 1 ≤ exitRound I own a) := by
  have hA' : I.v a e ≤ I.w a ↔ lastAbove I a (I.w a) < e.val + 1 := by
    constructor
    · intro hv
      by_contra hcon
      rw [not_lt] at hcon
      unfold lastAbove at hcon
      rcases (univ.filter fun e' : Fin m => I.w a < I.v a e').eq_empty_or_nonempty with h | h
      · rw [h, Finset.sup_empty] at hcon; simp at hcon
      · obtain ⟨e', he', heq⟩ := Finset.exists_mem_eq_sup _ h (fun e' : Fin m => e'.val + 1)
        rw [heq] at hcon
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
        have hle : e ≤ e' := by rw [Fin.le_def]; omega
        have := hA hle
        linarith
    · intro hl
      by_contra hcon
      rw [not_le] at hcon
      have : e.val + 1 ≤ lastAbove I a (I.w a) := by
        unfold lastAbove
        exact Finset.le_sup (f := fun e' : Fin m => e'.val + 1)
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcon)
      omega
  have hmono : ∀ h₁ h₂, h₁ ≤ h₂ →
      I.cost a (bundleAfter own h₁ a) ≤ I.cost a (bundleAfter own h₂ a) := by
    intro h₁ h₂ h12
    unfold Instance.cost
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hV.2 a e
    intro x hx
    unfold bundleAfter at hx ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hB : I.cost a (bundleAfter own e.val a) < 3 * I.w a ↔ e.val + 1 ≤ exitRound I own a := by
    have hem : e.val < m + 1 := by have := e.isLt; omega
    unfold exitRound
    simp only
    split_ifs with hS
    · constructor
      · intro hc
        by_contra hcon
        rw [not_le] at hcon
        have hmin := Finset.min'_mem _ hS
        simp only [Finset.mem_filter, Finset.mem_range] at hmin
        have := hmono (Finset.min' _ hS) e.val (by omega)
        linarith [hmin.2]
      · intro hle
        by_contra hcon
        rw [not_lt] at hcon
        have hmem : e.val ∈ (range (m + 1)).filter
            (fun h => 3 * I.w a ≤ I.cost a (bundleAfter own h a)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hem, hcon⟩
        have : _ ≤ e.val := Finset.min'_le _ e.val hmem
        omega
    · constructor
      · intro _; have := e.isLt; omega
      · intro _
        by_contra hcon
        rw [not_lt] at hcon
        exact hS ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hem, hcon⟩⟩
  refine ⟨hA', hB, ?_⟩
  unfold activeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hA', hB]
  exact And.comm
