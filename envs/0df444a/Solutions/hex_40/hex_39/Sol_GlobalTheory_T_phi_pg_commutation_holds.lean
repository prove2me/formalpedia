-- Prove2me | solution 1 for GlobalTheory.T.phi_pg_commutation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:41.062493+00:00
-- url     : https://prove2.me/submissions/48d5ca4b-e0c0-4256-8c8b-d4f5b4ba0e10

import Mathlib
import Definitions.hex_77.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHolds
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_15.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHoldsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_81.hex_46.Thm_GlobalTheory_CompanionTheory_BZPhiPG_phiPG
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PhiPG k := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.phiPG | exact GlobalTheory.CompanionTheory.BZPhiPG.phiPG | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.phiPG <;> assumption)
end _root_.GlobalTheory.T
