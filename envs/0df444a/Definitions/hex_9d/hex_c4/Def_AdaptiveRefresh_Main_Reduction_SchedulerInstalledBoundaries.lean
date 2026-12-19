-- Prove2me | Definitions.hex_9d.hex_c4.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledBoundaries
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInstalledBoundaries
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-18T16:44:53.763798+00:00
-- url     : https://prove2.me/theorems/9dc49f97-7bab-5e45-a7b5-e163f7567a82
-- title:
--   Installed scheduler phase interface
-- statement:
--   Link the verified program, native update, sampler, and publication interfaces.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_31.hex_f7.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootUpdate
import Definitions.hex_89.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerUpdatePublication
import Definitions.hex_95.hex_00.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeSampler

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private graphIDs from Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction



end AdaptiveRefresh.Main.Reduction


