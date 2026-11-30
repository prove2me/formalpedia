-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policy_iteration_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:06:37.878061+00:00
-- url     : https://prove2.me/submissions/780f8b88-8fc9-4a1e-899d-adc1393ca1e4

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP

lemma RDPPIT.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPPIT.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma RDPPIT.pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma RDPPIT.pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

open RDPPIT in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u u' : Robust.Control n m N) (s : ℕ)
    (hs : ∀ t : ℕ, s < t → Robust.policyValue M u t = Robust.robustValue M t)
    (hu' : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u' t i) (Robust.policyValue M u (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.policyValue M u (t.val + 1))) :
    ∀ t : ℕ, s ≤ t → Robust.policyValue M u' t = Robust.robustValue M t := by
  have key : ∀ k t, N ≤ t + k → s ≤ t → Robust.policyValue M u' t = Robust.robustValue M t := by
    intro k
    induction k with
    | zero =>
      intro t ht _
      rw [pv_ge M u' t (by omega), rv_ge M t (by omega)]
    | succ k ih =>
      intro t ht hst
      by_cases h : t < N
      · have e1 := ih (t + 1) (by omega) (by omega)
        have e2 := hs (t + 1) (by omega)
        rw [pv_lt M u' t h, rv_lt M t h, e1]
        funext i
        have hg : ∀ a, Robust.actionValue M ⟨t, h⟩ i (u' ⟨t, h⟩ i) (Robust.robustValue M (t + 1)) ≤
            Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
          intro a
          have := hu' ⟨t, h⟩ i a
          simp only at this
          rw [e2] at this
          exact this
        apply le_antisymm
        · exact le_ciInf hg
        · exact ciInf_le (Set.finite_range _).bddBelow _
      · rw [pv_ge M u' t h, rv_ge M t h]
  exact fun t hst => key N t (by omega) hst
