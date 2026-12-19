-- Prove2me | solution 1 for UpperTheory.V.Af.newformRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:41:45.104022+00:00
-- url     : https://prove2.me/submissions/7d552e74-c432-45f7-9132-1f19392a1234

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_bd.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformRepOf
import Definitions.hex_01.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSS
import Definitions.hex_e0.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_ExistsContRep
import Definitions.hex_45.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PNewform
import Theorems.hex_38.hex_17.Thm_UpperTheory_V_Af_admissibleReal
import Theorems.hex_3e.hex_b5.Thm_UpperTheory_V_Af_cuspSemisimpleReal
import Theorems.hex_fa.hex_50.Thm_UpperTheory_V_Af_newformRepOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V
namespace UpperTheory.V.Af
theorem _root_.solution :
    UpperTheory.V.Published.NewformRep :=
  UpperTheory.V.Af.newformRepOf UpperTheory.V.Af.cuspSemisimpleReal UpperTheory.V.Af.admissibleReal
end UpperTheory.V.Af
