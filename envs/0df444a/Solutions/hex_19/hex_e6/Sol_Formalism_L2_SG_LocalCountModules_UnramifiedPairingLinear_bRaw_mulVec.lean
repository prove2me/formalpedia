-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.bRaw_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:47:10.284371+00:00
-- url     : https://prove2.me/submissions/028d1901-bac5-42e2-ad76-e9ca22dd1fca

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Theorems.hex_40.hex_54.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_coe_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det)
    (v y' : Fin (r + 1) → O) :
    bRaw O cj Z (Z.mulVec v) y' = ∑ j, cj (y' j : E) * (v j : E) := by
  unfold bRaw
  have h1 : (fun i => ((Z.mulVec v i : O) : E)) = (Z.map O.subtype).mulVec (fun j => (v j : E)) :=
    funext (coe_mulVec O Z v)
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
