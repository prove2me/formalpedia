-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omQ_f__0478dba7dd63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:22.193626+00:00
-- url     : https://prove2.me/submissions/e0d75fe8-400c-439d-af33-0960e485edf9

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
import Theorems.hex_5b.hex_92.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om_f__69f846cdc73b
import Theorems.hex_a6.hex_16.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution (f f' : Fin (r + 1) → V) (hD : IsUnit (H.Dl f f' (r + 1))) (b : Fin (r + 1)) :
    H.h (omQ H f f') (f' b) = if b = Fin.last r then 1 else 0 := by
  rw [omQ, H.h_smul_left, h_om_f', ← dl_full]
  split_ifs
  · rw [← map_mul, Ring.inverse_mul_cancel _ hD, map_one]
  · exact mul_zero _
end Formalism.L2.SG.LocalCountModules.LocCntCommon
