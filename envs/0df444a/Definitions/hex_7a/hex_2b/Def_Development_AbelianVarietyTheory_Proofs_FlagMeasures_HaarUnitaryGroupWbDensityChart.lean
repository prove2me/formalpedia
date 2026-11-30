-- Prove2me | Definitions.hex_7a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryGroupWbDensityChart
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryGroupWbDensityChart
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:11:55.542363+00:00
-- url     : https://prove2.me/theorems/7a2b2e2b-c6a4-5a88-b4e6-16a58e8a4986
-- title:
--   Haar Unitary Group Wb Density Chart
-- statement:
--   Definitions and structural lemmas for Haar Unitary Group Wb Density Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryGroupWbDensityChart.lean

import Mathlib
import Definitions.hex_2c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_GaugeExists
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_63.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpperDens
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpperDensityBoundsAlmostHomogeneousMeasureStatement
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureBallEqLintegralUpperMeasureDensityStatement
import Definitions.hex_50.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAtZeroOfSqueezePowBoundsStatement
import Theorems.hex_4a.hex_ea.Thm_PI_RhsWLim_W_HU_amb_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal
namespace GlobalTheory.HaarDensChart
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU
variable {k r : ℕ}
instance : T2Space (Gp k r) := inferInstanceAs (T2Space {x : Mt k r // x ∈ amb k r})
instance : LocallyCompactSpace (Gp k r) :=
  (amb_closed (k := k) (r := r)).isClosedEmbedding_subtypeVal.locallyCompactSpace
end GlobalTheory.HaarDensChart
namespace GlobalTheory.HaarDensChart
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU GlobalTheory.MatHaarDensity
end GlobalTheory.HaarDensChart


