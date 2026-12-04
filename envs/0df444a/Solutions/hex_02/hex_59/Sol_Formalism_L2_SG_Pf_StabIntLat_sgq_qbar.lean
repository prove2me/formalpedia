-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntLat.sgq_qbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:21.331381+00:00
-- url     : https://prove2.me/submissions/7ab5a8be-9a20-4cbb-841d-806f4c476f06

import Mathlib
import Definitions.hex_a5.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnitCons
import Definitions.hex_8f.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgmPinvEq
import Theorems.hex_0d.hex_19.Thm_Formalism_L2_SG_Pf_StabIntLat_sgm_pinv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))
namespace Formalism.L2.SG.Pf.StabIntLat
theorem _root_.solution (q : FreeE w) : sgq w (qbar w q) = sgq w q :=
  sgm_pinv_eq w q.1.1 q.1.2 q.2.2
end Formalism.L2.SG.Pf.StabIntLat
