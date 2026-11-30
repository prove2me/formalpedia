-- Prove2me | Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptotic
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptotic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:46.233249+00:00
-- url     : https://prove2.me/theorems/7bf1836f-5038-5044-b38b-0e6cd4444f1a
-- title:
--   Gauge Measure Matrix Algebra Subgroup Local Asymptotic
-- statement:
--   Definitions and structural lemmas for Gauge Measure Matrix Algebra Subgroup Local Asymptotic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeMeasureMatrixAlgebraSubgroupLocalAsymptotic.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_60.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupSigmaFiniteUniqueStatement
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledIntegralOfDensityOneStatement
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartAlmostIsometricNearOneStatement
import Definitions.hex_f7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartSurjectiveNearOriginStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric
noncomputable section
namespace GlobalTheory.GaugeSubLoc
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.GaugeSubLoc


