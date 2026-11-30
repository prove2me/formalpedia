-- Prove2me | solution 1 for Csg.skirmishReachGoal_eq_SF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:13:18.229802+00:00
-- url     : https://prove2.me/submissions/497bdcfc-591d-4ee1-82ab-90833bbe2685

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_9c.hex_e3.Thm_Csg_skirmishReachGoal_pre1_empty
import Theorems.hex_72.hex_ab.Thm_Csg_CSG_subset_SF


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishCSG.SF ({SkirmishPos.home} : Set SkirmishPos) = {SkirmishPos.home} := by
  have hfixed : skirmishCSG.SFOrderHom ({SkirmishPos.home} : Set SkirmishPos)
      ({SkirmishPos.home} : Set SkirmishPos) = {SkirmishPos.home} := by
    change skirmishCSG.Pre1 ({SkirmishPos.home} : Set SkirmishPos) ∪ {SkirmishPos.home}
        = ({SkirmishPos.home} : Set SkirmishPos)
    rw [skirmishReachGoal_pre1_empty, Set.empty_union]
  exact le_antisymm
    ((skirmishCSG.SFOrderHom {SkirmishPos.home}).lfp_le_fixed hfixed)
    (skirmishCSG.subset_SF {SkirmishPos.home})
end Csg
