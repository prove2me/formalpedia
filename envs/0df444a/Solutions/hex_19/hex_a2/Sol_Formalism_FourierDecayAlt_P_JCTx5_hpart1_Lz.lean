-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.hpart1_Lz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:52:15.769302+00:00
-- url     : https://prove2.me/submissions/0374599e-3669-4605-bd9c-2a4f8daa6226

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_0a.hex_c3.Thm_Formalism_FourierDecayAlt_P_B4_hpk_inv
import Theorems.hex_19.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_inv
import Theorems.hex_e8.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_inv
import Theorems.hex_ae.hex_fe.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpk_inv
import Theorems.hex_d3.hex_94.Thm_Formalism_FourierDecayAlt_Q_QRR_hpk_inv
import Theorems.hex_45.hex_d3.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpk_inv
import Theorems.hex_5e.hex_35.Thm_Formalism_FourierDecayAlt_Q_TPresLie_hpk_inv
import Theorems.hex_ce.hex_f0.Thm_PIQnLT_Lz_conjTranspose
import Theorems.hex_1f.hex_25.Thm_PIQnLT_Lz_mul_hpk
import Theorems.hex_c5.hex_e3.Thm_PIQnLT_Lz_smul
import Theorems.hex_2d.hex_89.Thm_PIQnLT_Lz_sub
import Theorems.hex_d6.hex_00.Thm_PIQnLT_hpk_inv
import Theorems.hex_d0.hex_0a.Thm_PIQnLT_hpk_mul_Lz
import Theorems.hex_f9.hex_b2.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpk_inv
import Theorems.hex_64.hex_18.Thm_PI_QnRT_hpk_inv
import Theorems.hex_bd.hex_7e.Thm_QmCapCommW_hpk_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (Z : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ) :
    hpart1 (Hpk k (i + r')) (PIQnLT.Lz k i r' Z) = PIQnLT.Lz k i r' (hpart1 (Hpk k r') Z) := by
  unfold hpart1
  rw [PIQnLT.hpk_inv, PIQnLT.hpk_inv, PIQnLT.Lz_conjTranspose, PIQnLT.hpk_mul_Lz, PIQnLT.Lz_mul_hpk,
    PIQnLT.Lz_smul, PIQnLT.Lz_sub]
end Formalism.FourierDecayAlt.P.JCTx5
