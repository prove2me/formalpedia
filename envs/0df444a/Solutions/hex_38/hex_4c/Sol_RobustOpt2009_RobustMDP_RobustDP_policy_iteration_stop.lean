-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policy_iteration_stop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:52:35.243239+00:00
-- url     : https://prove2.me/submissions/99938163-b99e-4d49-8952-9cb0993c2eca

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_2c.hex_61.Thm_RobustOpt2009_RobustMDP_RobustDP_recursion_unique

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u : Robust.Control n m N)
    (hu : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u t i) (Robust.policyValue M u (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.policyValue M u (t.val + 1))) :
    ∀ t : ℕ, Robust.policyValue M u t = Robust.robustValue M t := by
  refine (RobustDP.recursion_unique M).1 (Robust.policyValue M u) ?_ ?_
  · intro t ht
    rw [Robust.policyValue, dif_neg (by omega)]
  · intro t h i
    have e : Robust.policyValue M u t i =
        Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
      conv_lhs => rw [Robust.policyValue, dif_pos h]
    rw [e]
    apply le_antisymm
    · exact le_ciInf fun a => hu ⟨t, h⟩ i a
    · exact ciInf_le (Set.finite_range _).bddBelow _
