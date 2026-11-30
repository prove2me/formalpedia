-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.bRaw_mem_of_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:57:20.724345+00:00
-- url     : https://prove2.me/submissions/dcdb965d-1a58-4644-bc4a-7369ccd66f86

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Theorems.hex_ba.hex_ca.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_exists_of_mk
import Theorems.hex_19.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_mulVec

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
theorem _root_.solution (hO : ∀ x ∈ O, cj x ∈ O) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
    (hu : IsUnit (Z.map O.subtype).det) {v : Fin (r + 1) → O} {c : O}
    (hv : (Submodule.Quotient.mk v : MbMod Z) = c • bCls Z) (y' : Fin (r + 1) → O) :
    bRaw O cj Z v y' ∈ O := by
  obtain ⟨w, rfl⟩ := exists_of_mk hv
  rw [bRaw_mulVec O cj Z hu]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hO _ (y' j).2) (w j).2
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
