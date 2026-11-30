-- Prove2me | solution 1 for Csg.skirmish_A_safe_hide_eq_singleton_hide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:13:36.094459+00:00
-- url     : https://prove2.me/submissions/2de0a2a4-b2a4-4b29-b0c9-2e28a35c466e

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_d8.hex_f9.Thm_Csg_skirmish_hide_mem_A_safe_hide
import Theorems.hex_07.hex_67.Thm_Csg_skirmish_run_not_mem_A_safe_hide

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishCSG.A (∅ : Set SniperMove) skirmishSafe SkirmishPos.hide = {SoldierMove.hide} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨skirmish_hide_mem_A_safe_hide, ?_⟩
  intro a1 ha1
  cases a1 with
  | hide => rfl
  | run => exact absurd ha1 skirmish_run_not_mem_A_safe_hide
end Csg
