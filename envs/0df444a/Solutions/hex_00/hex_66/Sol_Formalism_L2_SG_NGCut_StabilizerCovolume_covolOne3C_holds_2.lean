-- Prove2me | solution 2 for Formalism.L2.SG.NGCut.StabilizerCovolume.covolOne3C_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:46.347273+00:00
-- url     : https://prove2.me/submissions/eaf36d36-1056-4505-87a0-ac94011e1daf

import Mathlib
import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_5c.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartCG
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_be.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOne3CHolds
import Theorems.hex_46.hex_c9.Thm_Formalism_L2_SG_LatBAsm_stabilizer_lattice_twisted_prod
import Theorems.hex_84.hex_13.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_covolOne3C_of
import Theorems.hex_bd.hex_f4.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_stabilizerLatticeCoordinates_of
import Theorems.hex_62.hex_7c.Thm_Formalism_L2_S_Pv_Chart_chartC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.StabilizerCovolume
namespace Formalism.L2.SG.NGCut.StabilizerCovolume
theorem _root_.solution : Formalism.L2.SG.Pf.VolPinAsm.CovolOne3C :=
  covolOne3C_of Formalism.L2.S.Pv.Chart.chartC_holds (stabilizerLatticeCoordinates_of Formalism.L2.SG.LatBAsm.stabilizer_lattice_twisted_prod)
end Formalism.L2.SG.NGCut.StabilizerCovolume
