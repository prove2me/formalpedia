-- Prove2me | solution 1 for P07NormalizedEffectiveEightPairingRankTen
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:38:58.388156+00:00
-- url     : https://prove2.me/submissions/55b96bbb-7c3b-47dc-ad4b-c65ef4e4436c

import Theorems.hex_9c.hex_52.Thm_P07ZeroMixedEffectiveEightRankTwelve
import Theorems.hex_21.hex_66.Thm_P07NonzeroMixedPairingRankTen
set_option autoImplicit false

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8) :
    10 ≤ (P07FourForm.pairing g).rank := by
  classical
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_cases hex : ∃ s : Finset (Fin 8), s.card = 4 ∧
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 ∧ g s = 1
  · rcases hex with ⟨s, hs, hs2, hg⟩
    exact P07NonzeroMixedPairingRankTen g hA h3 s hs hs2 hg
  · have h2 : ∀ s : Finset (Fin 8), s.card = 4 →
        (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 → g s = 0 := by
      intro s hs hs2
      rcases binary (g s) with hz | ho
      · exact hz
      · exact (hex ⟨s, hs, hs2, ho⟩).elim
    have h := P07ZeroMixedEffectiveEightRankTwelve g hA h3 h2 heff
    omega

#print axioms solution
