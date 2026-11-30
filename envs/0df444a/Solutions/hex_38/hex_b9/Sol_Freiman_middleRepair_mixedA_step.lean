-- Prove2me | solution 1 for Freiman.middleRepair_mixedA_step
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:20:11.465643+00:00
-- url     : https://prove2.me/submissions/bf29e7a3-d6b9-4130-b9fc-1788e93a2854

import Theorems.hex_57.hex_a2.Thm_Freiman_middleRepair_mixedA_contacts
import Theorems.hex_27.hex_cb.Thm_Freiman_middleRepair_mixedA_goodness
import Theorems.hex_22.hex_0f.Thm_Freiman_middleRepair_row_regular_proper
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_9b.hex_98.Thm_Freiman_middleRepair_mixedA_outer
import Theorems.hex_1b.hex_08.Thm_Freiman_middle_interval_chain
import Definitions.hex_40.hex_4c.Def_Freiman_middleRepair

open Freiman

theorem solution :
    ∀ (c : MiddleCore) (t : ℝ), middleRegular c → middleRepairGood c → middleRowCondition c .mixedA → t∈middleCover c →
      middleRealized c t ∨ ∃ d : MiddleCore, middleRegular d ∧ middleRepairGood d ∧ middleRepairProper c d ∧ t∈middleCover d := by
  intro c t hc hg hr ht
  have hcontact := middleRepair_mixedA_contacts c hc hg hr
  have hgood := middleRepair_mixedA_goodness c hc hg hr
  have hreg := middleRepair_row_regular_proper middleRepair_child_regular c .mixedA hc
  have hout := middleRepair_mixedA_outer c hc hg hr
  have hmem := middle_interval_chain _ _ _ hcontact hout.1 hout.2 ht
  rcases hmem with ⟨d, hd, htd⟩
  exact Or.inr ⟨d, (hreg d hd).1, hgood d hd, (hreg d hd).2, htd⟩
