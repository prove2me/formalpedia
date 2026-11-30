-- Prove2me | solution 1 for quantum_minor_border_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:38:29.4604+00:00
-- url     : https://prove2.me/submissions/1a6b80e9-f367-4b37-a235-4992de36f471

import Definitions.hex_25.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderMinorRotation_QmBorderFullOf
import Definitions.hex_57.hex_bb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmBorderES
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_d8.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmSkip
import Definitions.hex_03.hex_43.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmBorderFull
import Theorems.hex_fa.hex_92.Thm_PI_qmBorderFull_of
import Theorems.hex_63.hex_09.Thm_quantum_minor_border_es
import Theorems.hex_9d.hex_a8.Thm_quantum_minor_column_expansion
import Theorems.hex_c2.hex_57.Thm_quantum_minor_row_expansion
import Theorems.hex_5d.hex_90.Thm_quantum_minor_skip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.QmBorderFull :=
  PI.qmBorderFull_of quantum_minor_border_es quantum_minor_column_expansion quantum_minor_row_expansion quantum_minor_skip
