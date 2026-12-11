-- Prove2me | solution 1 for DiamondRigidity.not_incomp_of_bot_top_mem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:41:26.892394+00:00
-- url     : https://prove2.me/submissions/87e97c7f-3993-45b6-8d57-e317038cba65

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_09.hex_dc.Thm_DiamondRigidity_not_incomp_below_of_bot_mem

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {U F : α → Prop}
    {bot top : α} (hU : ∀ x, F x → U x)
    (hbot_min : ∀ x, U x → P.le bot x) (htop_max : ∀ x, U x → P.le x top)
    (hbotF : F bot) (htopF : F top) (hdf : DiamondFree P F)
    {b c : α} (hbF : F b) (hcF : F c) : ¬ P.Incomp b c := by
  intro hinc
  have hb_lt_top : P.lt b top := by
    refine ⟨htop_max b (hU b hbF), ?_⟩
    intro heq; subst heq
    exact hinc.2 (htop_max c (hU c hcF))
  have hc_lt_top : P.lt c top := by
    refine ⟨htop_max c (hU c hcF), ?_⟩
    intro heq; subst heq
    exact hinc.1 (htop_max b (hU b hbF))
  exact not_incomp_below_of_bot_mem P hU hbot_min hbotF hdf hbF hcF htopF hb_lt_top hc_lt_top hinc
