-- Prove2me | solution 1 for DiamondRigidity.not_incomp_below_of_bot_mem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:41:15.503211+00:00
-- url     : https://prove2.me/submissions/a51c8195-d2bb-4d1d-af04-2167b2cfa5ae

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {U F : α → Prop}
    {bot : α} (hU : ∀ x, F x → U x) (hbot_min : ∀ x, U x → P.le bot x)
    (hbotF : F bot) (hdf : DiamondFree P F)
    {b c d : α} (hbF : F b) (hcF : F c) (hdF : F d)
    (hbd : P.lt b d) (hcd : P.lt c d) : ¬ P.Incomp b c := by
  intro hinc
  have hbot_lt_b : P.lt bot b := by
    refine ⟨hbot_min b (hU b hbF), ?_⟩
    intro heq; subst heq
    exact hinc.1 (hbot_min c (hU c hcF))
  have hbot_lt_c : P.lt bot c := by
    refine ⟨hbot_min c (hU c hcF), ?_⟩
    intro heq; subst heq
    exact hinc.2 (hbot_min b (hU b hbF))
  exact hdf bot b c d hbotF hbF hcF hdF ⟨hbot_lt_b, hbot_lt_c, hbd, hcd, hinc⟩
