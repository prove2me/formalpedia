-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.isGaussScaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:10.75015+00:00
-- url     : https://prove2.me/submissions/00d9cabc-6327-448f-af4b-eae956289c54

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_b4.hex_0b.Thm_GroundTheory_PAdicHodge_FrobeniusLift_eventually_gaussNorm_phi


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
namespace GroundTheory.PAdicHodge
namespace FrobeniusLift
theorem _root_.solution (F : FrobeniusLift K) : Robba.IsGaussScaling F.phi F.q :=
  fun f => FrobeniusLift.eventually_gaussNorm_phi f
end FrobeniusLift
end GroundTheory.PAdicHodge
