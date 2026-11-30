-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.BorderedDeterminants.borderLast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:20:18.600064+00:00
-- url     : https://prove2.me/submissions/61291432-866f-4691-a585-2c24270dcccf

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Theorems.hex_70.hex_05.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_qminor_sub
import Theorems.hex_b0.hex_9a.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_qdet_sub
import Theorems.hex_a1.hex_1b.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_bS_id
import Theorems.hex_fb.hex_87.Thm_P2M_Formalism_FourierDecayAlt_P_BorderedDeterminants_borderS__abd50ed5d9f5
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BorderedDeterminants
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
namespace Formalism.FourierDecayAlt.P.BorderedDeterminants
theorem _root_.solution : BorderLast := by
  intro A _ _ n E hE u
  have h := borderS' E (Fin.last n) Fin.castSucc hE (fun j => (Fin.castSucc_lt_last j).ne) u
  rw [bS_id] at h
  rw [qdet_sub]
  simp only [qminor_sub]
  exact h
end Formalism.FourierDecayAlt.P.BorderedDeterminants
