-- Prove2me | solution 1 for ReciprocityTheory.Coh.fiveTerm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:51:41.675071+00:00
-- url     : https://prove2.me/submissions/9bd9d266-4678-466a-89fa-54d35c060333

import Definitions.hex_4e.hex_03.Def_ReciprocityTheory_GroupCohomology_Transgression
import Definitions.hex_f4.hex_31.Def_ReciprocityTheory_GroupCohomology_FiveTerm
import Theorems.hex_32.hex_a8.Thm_ReciprocityTheory_Coh_transgression_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
universe u
namespace ReciprocityTheory.Coh
theorem _root_.solution : FiveTermStatement.{u} := by
  intro R _ G _ _ _ _ _ _ M _ N _ hN Q P hP I hI
  obtain ⟨tg, -, -, h₁, h₂⟩ := transgression_holds R G M N hN Q P hP I hI
  exact ⟨tg, h₁, h₂⟩
end ReciprocityTheory.Coh
