-- Prove2me | solution 2 for Formalism.L2.SG.Pf.StabIntSh.stabIntShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:20.160172+00:00
-- url     : https://prove2.me/submissions/94a582ca-958a-4191-950c-6f3e857dc2d5

import Mathlib
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLocGlob
import Definitions.hex_9f.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPf
import Theorems.hex_99.hex_bc.Thm_Formalism_HermitianLatticeCounting_P_IntegralityLocalGlobal_locGlob
import Theorems.hex_f9.hex_33.Thm_Formalism_L2_SG_Pf_StabIntSh_locGlob
import Theorems.hex_02.hex_07.Thm_Formalism_L2_SG_Pf_StabIntSh_locShapeG
import Theorems.hex_2c.hex_e2.Thm_Formalism_L2_SG_Pf_StabIntSh_locShapeL
import Theorems.hex_8c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_shapeNZ
import Theorems.hex_4b.hex_04.Thm_Formalism_L2_SG_Pf_StabIntSh_stabIntShape_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution (D : Formalism.BasicNotions.D7) : StabIntShapeC D :=
  stabIntShape_of locShapeL locShapeG locGlob shapeNZ
end Formalism.L2.SG.Pf.StabIntSh
