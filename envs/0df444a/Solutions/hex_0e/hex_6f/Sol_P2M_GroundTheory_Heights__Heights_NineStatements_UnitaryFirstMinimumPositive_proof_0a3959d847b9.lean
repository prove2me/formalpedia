-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryFirstMinimumPositive_proof_0a3959d847b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:45:53.142156+00:00
-- url     : https://prove2.me/submissions/d0331c17-7cf8-4e21-b053-275ae05f4ee7

import Mathlib
import Definitions.hex_32.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsTer
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
import Definitions.hex_6f.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Imports
import Theorems.hex_f3.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_proof_e9637f9c9352
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryFirstMinimumPositive
theorem _root_.solution : UnitaryFirstMinimumPositive.Statement :=
  fun D => FirstMinPos.proof D
end UnitaryFirstMinimumPositive
end GroundTheory.Heights₂.Heights.NineStatements
