-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annNorm_coeAnn_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:09:49.912333+00:00
-- url     : https://prove2.me/submissions/28fef70f-b0b2-43c9-94fb-b9c4694c2612

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (r : AnnRad ρ1 (inRad p ρ1)) (a b : (𝓣).Econ ρ1) :
    (𝓣).annNorm ρ1 (inRad p ρ1) r ((𝓣).coeAnn a - (𝓣).coeAnn b) =
      (𝓣).extNorm ρ1 (annIoc r) ((a : (𝓣).RobbaExt ρ1) - b) := by
  rw [← (𝓣).toAnn_coe, ← (𝓣).toAnn_coe, ← map_sub, (𝓣).annNorm_toAnn]
end GroundTheory.PAdicHodge.WAFrac
