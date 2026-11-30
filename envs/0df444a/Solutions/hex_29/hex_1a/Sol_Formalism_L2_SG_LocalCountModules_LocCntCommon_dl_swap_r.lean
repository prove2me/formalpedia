-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.dl_swap_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:30.139718+00:00
-- url     : https://prove2.me/submissions/f96f6e59-4831-477b-b07c-99e551a08ac4

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero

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
theorem _root_.solution (f f' : Fin (r + 1) → V) :
    H.Dl f' f r = M.L.cj (H.Dl f f' r) := by
  unfold HermSp.Dl
  rw [dif_pos (Nat.le_succ r), dif_pos (Nat.le_succ r), zhat_swap, Matrix.submatrix_map,
    ← Matrix.transpose_submatrix, Matrix.transpose_map, Matrix.det_transpose]
  exact (RingHom.map_det (M.L.cj : E →+* E) _).symm
end Formalism.L2.SG.LocalCountModules.LocCntCommon
