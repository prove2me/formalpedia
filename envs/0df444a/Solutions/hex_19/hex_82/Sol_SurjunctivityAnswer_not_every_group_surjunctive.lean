-- Prove2me | solution 1 for SurjunctivityAnswer.not_every_group_surjunctive
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:26:25.36654+00:00
-- url     : https://prove2.me/submissions/84f1ee2b-ba57-4293-ba71-be79b023b81c

import Mathlib
import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Definitions.hex_e3.hex_e9.Def_OddKaplansky
import Theorems.hex_4d.hex_62.Thm_OAI_OddKaplansky_main_theorem


theorem solution :
    ∃ (G : Type) (_ : Group G), ¬ GottschalkSurjunctivity.IsSurjunctive G := by
  have hm := OAI.OddKaplansky.main_theorem
  unfold OAI.OddKaplansky.MainClaim at hm
  obtain ⟨-, -, K, hKfield, hKfin, -, -, G, hG, -, -, a, b, -, -, hinj, hsurj⟩ := hm
  refine ⟨G, hG, fun hS => hsurj ?_⟩
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have : Nonempty K := ⟨0⟩
  refine hS K (OAI.OddKaplansky.cellular b) ?_ ?_ hinj
  · apply continuous_pi
    intro g
    simp only [OAI.OddKaplansky.cellular, Finsupp.sum]
    exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply _)
  · intro h x
    funext g
    simp only [OAI.OddKaplansky.cellular, GottschalkSurjunctivity.shift, mul_assoc]
