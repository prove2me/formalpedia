-- Prove2me | solution 1 for GlobalTheory.T.chebotarev_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:23.177172+00:00
-- url     : https://prove2.me/submissions/42e6b441-992c-4c12-81b8-1324a5d0531d

import Mathlib
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Theorems.hex_6d.hex_31.Thm_P2M_GlobalTheory_Published_chebotarevDegreeOne__50981e18e528


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ChebotarevDegreeOne := by
  first | exact @GlobalTheory.Published.chebotarevDegreeOne' | exact GlobalTheory.Published.chebotarevDegreeOne' | (intros; apply GlobalTheory.Published.chebotarevDegreeOne' <;> assumption)
end _root_.GlobalTheory.T
