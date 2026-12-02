-- Prove2me | solution 1 for QEC.Distillation.BK05T.fiveQubitMagicStateProtocol_reportedOutput_tInputError_of_tFidelity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:36.51185+00:00
-- url     : https://prove2.me/submissions/3a83fda8-b0bb-4b30-8775-e4d166831e99

import Theorems.hex_5a.hex_3d.Thm_QEC_Distillation_BK05T_bk05TFidelityError_lt_threshold_iff
import Theorems.hex_cb.hex_75.Thm_QEC_Distillation_BK05T_bk05TThreshold_lt_half
import Theorems.hex_8e.hex_5e.Thm_QEC_Distillation_BK05T_fiveQubitMagicStateProtocol_reportedOutput
import Theorems.hex_8c.hex_7b.Thm_QEC_Distillation_BK05T_fiveQubitAcceptedOutput_tInputError
import Definitions.hex_ac.hex_7d.Def_QEC_Distillation_FiveQubitT_Postselection
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic

theorem solution
    (rho : DensityOperator QubitSpace)
    (hfidelity : bk05TFidelityThreshold < tFidelity rho) :
    tInputError
        ((fiveQubitMagicStateProtocol (bk05TFidelityError rho)
          (bk05TFidelityError_nonneg rho) (bk05TFidelityError_le_one rho)).run.reportedOutput
          (fiveQubitMagicStateProtocol (bk05TFidelityError rho)
            (bk05TFidelityError_nonneg rho)
            (bk05TFidelityError_le_one rho)).behavior) =
      bk05TRecurrence (bk05TFidelityError rho) := by
  have hthreshold := (bk05TFidelityError_lt_threshold_iff rho).mpr hfidelity
  have hhalf : bk05TFidelityError rho ≤ 1 / 2 :=
    (hthreshold.trans bk05TThreshold_lt_half).le
  rw [fiveQubitMagicStateProtocol_reportedOutput]
  exact fiveQubitAcceptedOutput_tInputError
    (bk05TFidelityError rho) (bk05TFidelityError_nonneg rho) hhalf
