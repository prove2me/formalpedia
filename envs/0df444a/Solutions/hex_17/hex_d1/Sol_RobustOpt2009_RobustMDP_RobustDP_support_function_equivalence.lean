-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.support_function_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:42.80989+00:00
-- url     : https://prove2.me/submissions/780ea435-aaaf-4a50-acc0-35bb859bf33a

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP

lemma RDPSF.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPSF.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma RDPSF.pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma RDPSF.pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

open RDPSF in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M.toData = M'.toData)
    (hs : ∀ (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ),
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M.rows t i a) =
        sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M'.rows t i a)) :
    (∀ t : ℕ, Robust.robustValue M t = Robust.robustValue M' t) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ), Robust.policyValue M u t = Robust.policyValue M' u t) := by
  have hc : M.cost = M'.cost := congrArg Robust.Data.cost hD
  have hT : M.terminal = M'.terminal := congrArg Robust.Data.terminal hD
  have hav : ∀ t i a v, Robust.actionValue M t i a v = Robust.actionValue M' t i a v := by
    intro t i a v
    simp only [Robust.actionValue, hc, hs t i a v]
  constructor
  · have key : ∀ r t, N ≤ t + r → Robust.robustValue M t = Robust.robustValue M' t := by
      intro r
      induction r with
      | zero => intro t ht; rw [rv_ge M t (by omega), rv_ge M' t (by omega), hT]
      | succ r ih =>
        intro t ht
        by_cases h : t < N
        · rw [rv_lt M t h, rv_lt M' t h, ih (t + 1) (by omega)]
          funext i
          exact iInf_congr fun a => hav _ i a _
        · rw [rv_ge M t h, rv_ge M' t h, hT]
    exact fun t => key N t (by omega)
  · intro u
    have key : ∀ r t, N ≤ t + r → Robust.policyValue M u t = Robust.policyValue M' u t := by
      intro r
      induction r with
      | zero => intro t ht; rw [pv_ge M u t (by omega), pv_ge M' u t (by omega), hT]
      | succ r ih =>
        intro t ht
        by_cases h : t < N
        · rw [pv_lt M u t h, pv_lt M' u t h, ih (t + 1) (by omega)]
          funext i
          exact hav _ i _ _
        · rw [pv_ge M u t h, pv_ge M' u t h, hT]
    exact fun t => key N t (by omega)
