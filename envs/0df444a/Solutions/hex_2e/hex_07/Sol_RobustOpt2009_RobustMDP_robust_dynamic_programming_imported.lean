-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.robust_dynamic_programming_imported
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:42:19.086389+00:00
-- url     : https://prove2.me/submissions/5fff4dc6-b06b-40e1-8b01-c8e6364e4e8f

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_c1.hex_41.Thm_RobustOpt2009_RobustMDP_RobustDP_row_max_attained
import Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation
import Theorems.hex_62.hex_42.Thm_RobustOpt2009_RobustMDP_RobustDP_cost_eq_of_attaining
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (M : Robust.Model n m N) (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
      IsLeast (Set.range fun u : Robust.Control n m N =>
        Robust.worstCost M u t (Robust.pointMass i)) (Robust.robustValue M t i)) ∧
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q)
      (∑ i, q i * Robust.robustValue M 0 i) ∧
    (∃ u : Robust.Control n m N, Robust.Greedy M u) ∧
    (∃ P : Robust.Nature M, Robust.WorstRows M P) ∧
    (∀ u : Robust.Control n m N, Robust.Greedy M u →
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        Robust.worstCost M u t (Robust.pointMass i) = Robust.robustValue M t i) ∧
      IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val 0 q)
        (∑ i, q i * Robust.robustValue M 0 i)) ∧
    (∀ (u : Robust.Control n m N) (P : Robust.Nature M),
      Robust.Greedy M u → Robust.WorstRows M P →
      Robust.costFrom M.toData u P.val 0 q = ∑ i, q i * Robust.robustValue M 0 i) ∧
    (∀ u : Robust.Control n m N,
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        IsGreatest (Set.range fun P : Robust.Nature M =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i)) (Robust.policyValue M u t i)) ∧
      IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val 0 q)
        (∑ i, q i * Robust.policyValue M u 0 i)) := by
  have hqn : ∀ i, 0 ≤ q i := hq.1
  obtain ⟨hle0, hgv0, ⟨u0, hu0⟩⟩ := RobustDP.robust_value_vs_policy_value M
  have hle : ∀ (u : Robust.Control n m N) t i,
      Robust.robustValue M t i ≤ Robust.policyValue M u t i := hle0
  have hgv : ∀ u, Robust.Greedy M u → ∀ t, Robust.policyValue M u t = Robust.robustValue M t :=
    hgv0
  have pm_nonneg : ∀ (i : Fin n) (j : Fin n), 0 ≤ Robust.pointMass i j := by
    intro i j; unfold Robust.pointMass; split_ifs <;> norm_num
  have pm_sum : ∀ (i : Fin n) (x : Fin n → ℝ), ∑ j, Robust.pointMass i j * x j = x i := by
    intro i x; simp [Robust.pointMass]
  have wc : ∀ (u : Robust.Control n m N) (t : ℕ) (q : Fin n → ℝ), (∀ i, 0 ≤ q i) →
      Robust.worstCost M u t q = ∑ i, q i * Robust.policyValue M u t i :=
    fun u t q hq => (RobustDP.policy_evaluation M u t q hq).csSup_eq
  refine ⟨?_, ?_, ⟨u0, hu0⟩, ?_, ?_, ?_, ?_⟩
  · intro t _ i
    refine ⟨⟨u0, ?_⟩, ?_⟩
    · simp only
      rw [wc u0 t _ (pm_nonneg i), pm_sum, hgv u0 hu0]
    · rintro _ ⟨u, rfl⟩
      simp only
      rw [wc u t _ (pm_nonneg i), pm_sum]
      exact hle u t i
  · refine ⟨⟨u0, ?_⟩, ?_⟩
    · simp only
      rw [wc u0 0 _ hqn, hgv u0 hu0]
    · rintro _ ⟨u, rfl⟩
      simp only
      rw [wc u 0 _ hqn]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle u 0 i) (hqn i)
  · have := fun (t : Fin N) (i : Fin n) (a : Fin m) =>
      RobustDP.row_max_attained (M.rows t i a) (M.rows_nonempty t i a) (M.rows_closed t i a)
        (M.rows_simplex t i a) (Robust.robustValue M (t.val + 1))
    choose f hf1 hf2 using this
    exact ⟨⟨f, hf1⟩, hf2⟩
  · intro u hu
    refine ⟨fun t _ i => ?_, ?_⟩
    · rw [wc u t _ (pm_nonneg i), pm_sum, hgv u hu]
    · have := RobustDP.policy_evaluation M u 0 q hqn
      rwa [hgv u hu] at this
  · intro u P hu hP
    have H : ∀ (t : Fin N) (i : Fin n),
        IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * Robust.policyValue M u (t.val + 1) j) ''
          M.rows t i (u t i)) (∑ j, P.val t i (u t i) j * Robust.policyValue M u (t.val + 1) j) := by
      intro t i
      rw [hgv u hu]
      exact hP t i (u t i)
    rw [RobustDP.cost_eq_of_attaining M u P H 0 q, hgv u hu]
  · intro u
    refine ⟨fun t _ i => ?_, RobustDP.policy_evaluation M u 0 q hqn⟩
    have := RobustDP.policy_evaluation M u t _ (pm_nonneg i)
    rwa [pm_sum] at this
