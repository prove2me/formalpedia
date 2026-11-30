-- Prove2me | Definitions.hex_0f.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartComparison
-- name    : GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartComparison
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T13:15:43.82213+00:00
-- url     : https://prove2.me/theorems/0f7e2a85-687f-49ee-aea9-15761098bb6a
-- title:
--   PChart Comparison
-- statement:
--   Definitions and structural lemmas for PChart Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PChartComparison.lean

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_34.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StatementsTruncPsh
import Definitions.hex_17.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StatementsTruncTransfer
import Theorems.hex_cb.hex_f7.Thm_P2M_ReciprocityTheory_AnForm_A_polyMax_le__638c0d78514a
import Theorems.hex_14.hex_f0.Thm_P2M_ReciprocityTheory_AnForm_A_polyMax_mono__555a93f5b347
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm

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
open Metric
open ReciprocityTheory.AnForm.A (polyMax molli mollify_thm polyMax_le' polyMax_mono')
noncomputable section
end
end GroundTheory.Heights₂.Heights.Regular


