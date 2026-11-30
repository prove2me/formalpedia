-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.value_depends_on_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:38:13.175724+00:00
-- url     : https://prove2.me/submissions/8dbcc961-cdd7-4c8a-b2b2-5b9665e58902

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP

lemma RDPTail.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPTail.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma RDPTail.pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma RDPTail.pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

open RDPTail in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N) (s : ℕ)
    (hc : ∀ (t : Fin N) i a, s ≤ t.val → M.cost t i a = M'.cost t i a)
    (hr : ∀ (t : Fin N) i a, s ≤ t.val → M.rows t i a = M'.rows t i a)
    (hT : M.terminal = M'.terminal) :
    (∀ t : ℕ, s ≤ t → Robust.robustValue M t = Robust.robustValue M' t) ∧
    (∀ u u' : Robust.Control n m N, (∀ t : Fin N, s ≤ t.val → u t = u' t) →
      ∀ t : ℕ, s ≤ t → Robust.policyValue M u t = Robust.policyValue M' u' t) := by
  have hav : ∀ (t : Fin N) i a (v : Fin n → ℝ), s ≤ t.val →
      Robust.actionValue M t i a v = Robust.actionValue M' t i a v := by
    intro t i a v ht
    unfold Robust.actionValue
    rw [hc t i a ht, hr t i a ht]
  constructor
  · have key : ∀ k t, N ≤ t + k → s ≤ t → Robust.robustValue M t = Robust.robustValue M' t := by
      intro k
      induction k with
      | zero =>
        intro t ht _
        rw [rv_ge M t (by omega), rv_ge M' t (by omega), hT]
      | succ k ih =>
        intro t ht hs
        by_cases h : t < N
        · have e := ih (t + 1) (by omega) (by omega)
          rw [rv_lt M t h, rv_lt M' t h, e]
          funext i
          exact iInf_congr fun a => hav ⟨t, h⟩ i a _ hs
        · rw [rv_ge M t h, rv_ge M' t h, hT]
    exact fun t hs => key N t (by omega) hs
  · intro u u' hu
    have key : ∀ k t, N ≤ t + k → s ≤ t →
        Robust.policyValue M u t = Robust.policyValue M' u' t := by
      intro k
      induction k with
      | zero =>
        intro t ht _
        rw [pv_ge M u t (by omega), pv_ge M' u' t (by omega), hT]
      | succ k ih =>
        intro t ht hs
        by_cases h : t < N
        · have e := ih (t + 1) (by omega) (by omega)
          rw [pv_lt M u t h, pv_lt M' u' t h, e]
          funext i
          rw [hu ⟨t, h⟩ hs]
          exact hav ⟨t, h⟩ i _ _ hs
        · rw [pv_ge M u t h, pv_ge M' u' t h, hT]
    exact fun t hs => key N t (by omega) hs
