-- Prove2me | Definitions.hex_e0.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ChartFun
-- name    : GroundTheory_HeightsAndTheta_Heights_Regularisation_ChartFun
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T12:50:42.923931+00:00
-- url     : https://prove2.me/theorems/e05f4c0d-002f-4d0b-b0b5-d6e31727a987
-- title:
--   Chart Fun
-- statement:
--   Definitions and structural lemmas for Chart Fun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ChartFun.lean

import Mathlib
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_04.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StatementsChartBounds
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_85.hex_48.Thm_ReciprocityTheory_AnForm_A_regMax_ge
import Theorems.hex_b5.hex_b5.Thm_ReciprocityTheory_AnForm_A_regMax_le
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology
open ReciprocityTheory.AnForm.A (Mollifier tmax regMax le_tmax tmax_le regMax_ge regMax_le)
noncomputable section
namespace LogLogRegularisation
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : ReciprocityTheory.AnForm.M.FinHolAtlas D X}
end LogLogRegularisation
end
end GroundTheory.Heights₂.Heights.Regular


