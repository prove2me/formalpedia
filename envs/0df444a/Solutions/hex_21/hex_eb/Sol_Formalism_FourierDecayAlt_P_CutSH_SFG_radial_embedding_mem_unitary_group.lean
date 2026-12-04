-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.radial_embedding_mem_unitary_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:35.802988+00:00
-- url     : https://prove2.me/submissions/ae06f708-e337-4561-985d-d47caa0e9f94

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtGV
import Theorems.hex_41.hex_96.Thm_Formalism_FourierDecayAlt_P_PBE_castM_GV
import Theorems.hex_3c.hex_91.Thm_Formalism_FourierDecayAlt_P_Ux10_Rn_mem
import Theorems.hex_9f.hex_ec.Thm_Formalism_FourierDecayAlt_P_Ux6_Rn_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
theorem _root_.solution {k ρ m : ℕ} (e : ρ + 1 = m) (x : U.RC k 1 ρ) : rn1 e x ∈ B.GV k m := by
  exact PBE.castM_GV e (PBE.castM_GV _ (Ux6.Rn_mem x))
end Formalism.FourierDecayAlt.P.CutSH.SFG
