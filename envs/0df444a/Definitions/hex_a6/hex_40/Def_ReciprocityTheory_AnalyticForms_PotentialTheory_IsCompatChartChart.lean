-- Prove2me | Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
-- name    : ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:49.390536+00:00
-- url     : https://prove2.me/theorems/a640d21e-09df-40eb-b4cd-f1dd1f420ae3
-- title:
--   Is Compat Chart Chart
-- statement:
--   Definitions and structural lemmas for Is Compat Chart Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/IsCompatChartChart.lean

import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_78.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ProjectiveLineZeroFormHolds
import Theorems.hex_33.hex_70.Thm_ReciprocityTheory_AnForm_A_log_norm_integral_formula_snc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt densV PoincareLelongData log_norm_integral_formula_snc)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
end
end ReciprocityTheory.AnForm.M.PLAux


