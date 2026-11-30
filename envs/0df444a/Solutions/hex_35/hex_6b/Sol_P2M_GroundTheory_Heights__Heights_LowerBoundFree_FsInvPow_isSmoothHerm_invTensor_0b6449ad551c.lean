-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_invTensor_0b6449ad551c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:45.790579+00:00
-- url     : https://prove2.me/submissions/3979b22b-642a-44bd-8c8f-22de6710d642

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Theorems.hex_60.hex_65.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsHerm_3f00ec7c7b59
import Theorems.hex_45.hex_65.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsMulti_0bec533476d0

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
theorem _root_.solution : IsSmoothHerm (invTensor ι) := by
  show ContDiffOn ℝ _ (fun z => (fsHerm ι (fun _ => -1)).h z * (GroundTheory.Heights₂.Heights.fsMulti ι).h z) _
  exact (isSmoothHerm_fsHerm _).mul isSmoothHerm_fsMulti
end GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
