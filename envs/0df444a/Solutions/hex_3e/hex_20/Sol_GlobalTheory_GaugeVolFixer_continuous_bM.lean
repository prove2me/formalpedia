-- Prove2me | solution 1 for GlobalTheory.GaugeVolFixer.continuous_bM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:37.976133+00:00
-- url     : https://prove2.me/submissions/83519794-be47-4392-a23c-85942c92cb59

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
namespace GlobalTheory.GaugeVolFixer
theorem _root_.solution : Continuous (bM k r) := by
  show Continuous fun y : Mt k r => (((Ew k r)ᵀ * Matrix.of y * Ew k r : Matrix (Fin k) (Fin k) ℂ))
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
end GlobalTheory.GaugeVolFixer
