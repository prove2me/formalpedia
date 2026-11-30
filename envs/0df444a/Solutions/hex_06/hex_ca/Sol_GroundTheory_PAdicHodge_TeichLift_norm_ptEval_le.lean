-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_ptEval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:31.897592+00:00
-- url     : https://prove2.me/submissions/39d56bbf-b259-4f82-9834-d30c643b3432

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_28.hex_97.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_ptEval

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ ≤ ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) :
    ‖T.ptEval hξ hr x‖ ≤ T.extNorm ρ0 (T.ptRadIoc hξ hr) x :=
  Completion.induction_on x
    (isClosed_le ((T.continuous_ptEval hξ hr).norm) (T.continuous_extNorm _))
    fun b => by
      rw [ptEval_coe, extNorm_coe]
      exact T.norm_ptEvalB_le hξ (T.convergesAt_rad ρ0 b (T.ptRadIoc hξ hr))
end GroundTheory.PAdicHodge.TeichLift
