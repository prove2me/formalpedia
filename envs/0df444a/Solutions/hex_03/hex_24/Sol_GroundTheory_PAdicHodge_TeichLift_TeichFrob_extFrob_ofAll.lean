-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_ofAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:49:23.558536+00:00
-- url     : https://prove2.me/submissions/81998a68-5a75-4109-8b1d-c9dd340e9853

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
namespace TeichFrob
theorem _root_.solution (F : T.TeichFrob) {b : T.B} (hb : T.ConvAll b)
    (σ : Set.Ioo (0 : ℝ) 1) :
    F.extFrob σ (T.ofAll b hb σ) = T.ofAll (F.toB b) (F.convAll_toB hb) (F.powRadius σ) := by
  rw [ofAll, F.extFrob_coe]; rfl
end TeichFrob
end GroundTheory.PAdicHodge.TeichLift
