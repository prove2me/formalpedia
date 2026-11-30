-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.lamL_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:02:08.893134+00:00
-- url     : https://prove2.me/submissions/9723f81f-a25e-491f-9f44-f30c49521d75

import Definitions.hex_3f.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_MemHeadColsIff
import Definitions.hex_b8.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DetSmulMk
import Theorems.hex_a3.hex_f5.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det)
    (w : Fin (r + 1) → O) : lamL O Z (Z.mulVec w) = (w (Fin.last r) : E) := by
  rw [lamL_apply, lamC]
  have hv : (fun j => ((Z.mulVec w j : O) : E)) = (Z.map O.subtype).mulVec (fun j => (w j : E)) := by
    funext j
    exact RingHom.map_mulVec O.subtype Z w j
  rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
