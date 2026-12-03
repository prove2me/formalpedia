-- Prove2me | solution 1 for cutoff_plain_and_smoothed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T23:31:17.81575+00:00
-- url     : https://prove2.me/submissions/b16669c5-97bf-405f-8a54-61ddedfb110d

import Definitions.hex_b3.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_UnitaryCorollaryBothForms
import Definitions.hex_9d.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CutoffPlainAndSmoothed
import Theorems.hex_fd.hex_09.Thm_PI_UnitaryCorollaryDerivatives_unitary_corollary_both_forms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem _root_.solution : Formalism.FourierDecayAlt.U.StarBoundOfCutoffOperator ∧ Formalism.FourierDecayAlt.U.StarBoundOfTwoCutoffOperator := by
  first
  | exact ⟨(PI.UnitaryCorollaryDerivatives.unitary_corollary_both_forms).1, (PI.UnitaryCorollaryDerivatives.unitary_corollary_both_forms).2⟩
  | (intros; exact ⟨(PI.UnitaryCorollaryDerivatives.unitary_corollary_both_forms).1, (PI.UnitaryCorollaryDerivatives.unitary_corollary_both_forms).2⟩)
  | (apply PI.UnitaryCorollaryDerivatives.unitary_corollary_both_forms <;> first | assumption | infer_instance)
