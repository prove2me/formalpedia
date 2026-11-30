-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.digLe_one_of_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:10.06117+00:00
-- url     : https://prove2.me/submissions/4288a8fc-1955-4efe-afd8-523025665065

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff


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
theorem _root_.solution {x : Γ} (hx : x ∈ T.int) : T.DigLe x 1 := T.mem_int_iff.1 hx
end GroundTheory.PAdicHodge.TeichLift
