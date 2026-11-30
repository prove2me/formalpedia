-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.robustValue_state_interpretation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:18.820011+00:00
-- url     : https://prove2.me/submissions/4f0df5de-4bf7-446c-a071-0175f9a2d123

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_b7.hex_19.Thm_RobustOpt2009_RobustMDP_RobustDP_saddle_value

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : ℕ) (i : Fin n) :
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u t (Robust.pointMass i))
      (Robust.robustValue M t i) := by
  have hq : ∀ j, 0 ≤ Robust.pointMass i j := by
    intro j; unfold Robust.pointMass; split_ifs <;> norm_num
  have h := (RobustDP.saddle_value M t (Robust.pointMass i) hq).1
  have hs : ∑ j, Robust.pointMass i j * Robust.robustValue M t j = Robust.robustValue M t i := by
    simp [Robust.pointMass]
  rwa [hs] at h
