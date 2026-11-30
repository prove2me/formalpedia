-- Prove2me | solution 1 for qnTInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T12:01:15.211189+00:00
-- url     : https://prove2.me/submissions/69a860dd-6a6b-483b-a5d0-e9595962cad1

import Definitions.hex_48.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TorusInvariance_QnTInvOf
import Definitions.hex_a0.hex_d9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnMinorLeft
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_46.hex_b7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovHat
import Definitions.hex_6d.hex_ec.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CovariantHatSqOfLin
import Definitions.hex_a1.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnTInv
import Theorems.hex_64.hex_b0.Thm_Formalism_FourierDecayAlt_Q_TInvW_qnTInv_of
import Theorems.hex_83.hex_59.Thm_PI_contractionsCovariant_iff
import Theorems.hex_d5.hex_3a.Thm_covariant_det_of_lin
import Theorems.hex_15.hex_3d.Thm_covariant_hat_of_lin
import Theorems.hex_e2.hex_0e.Thm_covariant_hat_sq_of_lin
import Theorems.hex_eb.hex_63.Thm_covariant_linear
import Theorems.hex_13.hex_65.Thm_qnEabGl
import Theorems.hex_9c.hex_f2.Thm_qnEabPres
import Theorems.hex_90.hex_36.Thm_qnMinorLeft


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.TInvariant :=
  Formalism.FourierDecayAlt.Q.TInvW.qnTInv_of
    (PI.contractionsCovariant_iff.2
      ⟨covariant_det_of_lin covariant_linear, covariant_hat_of_lin covariant_linear, covariant_hat_sq_of_lin covariant_linear⟩)
    qnEabPres qnEabGl qnMinorLeft
