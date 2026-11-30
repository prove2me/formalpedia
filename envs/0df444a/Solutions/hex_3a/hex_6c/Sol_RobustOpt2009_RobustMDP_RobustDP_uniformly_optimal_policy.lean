-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.uniformly_optimal_policy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:47.811034+00:00
-- url     : https://prove2.me/submissions/fa9abc2d-d6cf-47db-a5f4-3a98e7bccbec

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) :
    (∀ (t : ℕ) (i : Fin n),
      IsLeast (Set.range fun u : Robust.Control n m N => Robust.policyValue M u t i)
        (Robust.robustValue M t i)) ∧
    ∃ u : Robust.Control n m N, ∀ (t : ℕ) (i : Fin n),
      Robust.policyValue M u t i = Robust.robustValue M t i := by
  obtain ⟨hle, hgr, ⟨u, hu⟩⟩ := RobustDP.robust_value_vs_policy_value M
  have hopt : ∀ (t : ℕ) (i : Fin n), Robust.policyValue M u t i = Robust.robustValue M t i :=
    fun t i => congrFun (hgr u hu t) i
  refine ⟨fun t i => ⟨⟨u, hopt t i⟩, ?_⟩, ⟨u, hopt⟩⟩
  rintro _ ⟨u', rfl⟩
  exact hle u' t i
