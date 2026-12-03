-- Prove2me | solution 2 for cutoff_plain_and_smoothed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:21:38.589825+00:00
-- url     : https://prove2.me/submissions/f55bc595-3510-4810-a494-fc70bad02ad8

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

theorem _root_.solution : Formalism.FourierDecayAlt.U.StarBoundOfCutoffOperator ∧ Formalism.FourierDecayAlt.U.StarBoundOfTwoCutoffOperator := PI.UnitaryCorollaryDerivatives.unitary_corollary_both_forms
