-- Prove2me | solution 1 for fglChordFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:12.498285+00:00
-- url     : https://prove2.me/submissions/69789069-e12f-4519-b26e-ab6b738037d0

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_da.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_FormalGroupChordFactor
import Definitions.hex_e7.hex_75.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglChordFactor
import Theorems.hex_cd.hex_d7.Thm_PI_FglChordFactor_Wk_formal_group_chord_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.FglChordFactor.Lemma := PI.FglChordFactor.Wk.formal_group_chord_factor
