-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ofAll_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:21.282518+00:00
-- url     : https://prove2.me/submissions/aaa4cac4-0097-437c-a95f-ae267006b2ad

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub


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
theorem _root_.solution {a b : T.B} (ha : T.ConvAll a) (hb : T.ConvAll b) (σ : Set.Ioo (0 : ℝ) 1) :
    T.ofAll (a - b) (ha.sub hb) σ = T.ofAll a ha σ - T.ofAll b hb σ := by
  rw [ofAll, ofAll, ofAll, ← Completion.coe_sub]; rfl
end GroundTheory.PAdicHodge.TeichLift
