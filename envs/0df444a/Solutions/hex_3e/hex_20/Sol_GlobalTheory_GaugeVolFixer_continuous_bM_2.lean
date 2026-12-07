-- Prove2me | solution 2 for GlobalTheory.GaugeVolFixer.continuous_bM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:34:24.611492+00:00
-- url     : https://prove2.me/submissions/c550ad1a-7186-41cd-aa3a-e3d99adc8e5f

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}
theorem solution : Continuous (bM k r) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
