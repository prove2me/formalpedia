-- Prove2me | solution 1 for Csg.skirmish_run_not_mem_A_safe_hide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:12:07.121905+00:00
-- url     : https://prove2.me/submissions/c51ff8fc-3e08-4f6d-99f4-41fd1d7c4574

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_de.hex_d3.Thm_Csg_skirmishK_support_hide_run_throw


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    SoldierMove.run ∉ skirmishCSG.A (∅ : Set SniperMove) skirmishSafe SkirmishPos.hide := by
  intro hrun
  rcases hrun SniperMove.throw with h | h
  · exact h
  · rw [skirmishK_support_hide_run_throw] at h
    exact absurd (Set.singleton_subset_iff.mp h) (by decide)
end Csg
