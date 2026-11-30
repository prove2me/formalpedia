-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.recursion_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:16:49.268547+00:00
-- url     : https://prove2.me/submissions/d414c1d6-16a2-46d0-88fa-958e806edffa

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) :
    (∀ w : ℕ → Fin n → ℝ, (∀ t, N ≤ t → w t = M.terminal) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i = ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) →
      ∀ t, w t = Robust.robustValue M t) ∧
    (∀ (u : Robust.Control n m N) (w : ℕ → Fin n → ℝ), (∀ t, N ≤ t → w t = M.terminal) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i = Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))) →
      ∀ t, w t = Robust.policyValue M u t) := by
  constructor
  · intro w hT hrec
    have key : ∀ k t, N ≤ t + k → w t = Robust.robustValue M t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        rw [hT t (by omega), Robust.robustValue, dif_neg (by omega)]
      | succ k ih =>
        intro t ht
        by_cases h : t < N
        · have e := ih (t + 1) (by omega)
          funext i
          rw [hrec t h i, Robust.robustValue, dif_pos h, e]
        · rw [hT t (by omega), Robust.robustValue, dif_neg h]
    exact fun t => key N t (by omega)
  · intro u w hT hrec
    have key : ∀ k t, N ≤ t + k → w t = Robust.policyValue M u t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        rw [hT t (by omega), Robust.policyValue, dif_neg (by omega)]
      | succ k ih =>
        intro t ht
        by_cases h : t < N
        · have e := ih (t + 1) (by omega)
          funext i
          rw [hrec t h i, Robust.policyValue, dif_pos h, e]
        · rw [hT t (by omega), Robust.policyValue, dif_neg h]
    exact fun t => key N t (by omega)
