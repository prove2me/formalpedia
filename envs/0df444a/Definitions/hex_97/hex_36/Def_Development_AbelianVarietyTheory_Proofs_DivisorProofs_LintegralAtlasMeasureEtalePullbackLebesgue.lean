-- Prove2me | Definitions.hex_97.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgue
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:02:43.814608+00:00
-- url     : https://prove2.me/theorems/9736f00a-31ea-4506-8ce8-4df0fab4ba4c
-- title:
--   Lintegral Atlas Measure Etale Pullback Lebesgue
-- statement:
--   Definitions and structural lemmas for Lintegral Atlas Measure Etale Pullback Lebesgue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAtlasMeasureEtalePullbackLebesgue.lean

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_7b.hex_46.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalcC
import Definitions.hex_68.hex_e9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_MeasurableSetImageOfIsLocalHomeomorph
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_44.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsLocalHomeomorphStatement
import Definitions.hex_a4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDetIsFrameOnCanonicalWeightStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
namespace GlobalTheory.EtaleMeasure
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
def rho (A : WeightedAtlas n Y ι La) (U : Set Y) (z : Y → V n) (x : U) : ℝ≥0∞ :=
  ENNReal.ofReal (A.nsq A.kap (jdet A z) x)⁻¹
end
end GlobalTheory.EtaleMeasure
namespace GlobalTheory.EtaleMeasure
end GlobalTheory.EtaleMeasure


