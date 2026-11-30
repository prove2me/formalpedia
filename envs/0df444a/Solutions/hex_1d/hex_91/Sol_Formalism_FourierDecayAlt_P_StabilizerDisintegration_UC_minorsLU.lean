-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.minorsLU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:52.243939+00:00
-- url     : https://prove2.me/submissions/ddacbabe-0dfa-497c-aefc-a5a02945f6e5

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_a0.hex_ce.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_det_LT
import Theorems.hex_e9.hex_c5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_det_UT
import Theorems.hex_a3.hex_af.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_sub_mul_left
import Theorems.hex_cd.hex_5d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_sub_mul_right
import Theorems.hex_b5.hex_f6.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_LT_sub
import Theorems.hex_ab.hex_d8.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_UT_sub
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution : MinorsLU := by
  unfold MinorsLU
  intro r L M U hL hU
  refine ⟨by rw [Matrix.det_mul, Matrix.det_mul, det_LT hL, det_UT hU, one_mul, mul_one], ?_⟩
  rw [sub_mul_right _ _ (fun j => hU.1 _ _ (Fin.castSucc_lt_last j)),
    sub_mul_left _ _ (fun i => hL.1 _ _ (Fin.castSucc_lt_last i)),
    Matrix.det_mul, Matrix.det_mul, det_LT (LT_sub hL), det_UT (UT_sub hU), one_mul, mul_one]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
