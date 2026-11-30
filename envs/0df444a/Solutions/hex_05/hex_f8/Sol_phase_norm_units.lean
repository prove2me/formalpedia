-- Prove2me | solution 1 for phase_norm_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:33.098677+00:00
-- url     : https://prove2.me/submissions/764196f0-ae9d-4afc-a2ae-678dcc3aa464

import Mathlib
import Definitions.hex_41.hex_8d.Def_Formalism_PeriodIntegrals_PhNormUnits
import Definitions.hex_34.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsOfCalculation
import Definitions.hex_27.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhNormUnits
import Theorems.hex_ca.hex_fc.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_norm_units_of_calculation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.PhNormUnits.Target := PI.PhNormUnits.UnitaryGroupMassFormula.norm_units_of_calculation
