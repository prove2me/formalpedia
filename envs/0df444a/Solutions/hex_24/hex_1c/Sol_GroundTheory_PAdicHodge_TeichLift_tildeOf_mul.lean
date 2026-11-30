-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.tildeOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:54.930299+00:00
-- url     : https://prove2.me/submissions/5e54e788-4784-45d0-ab3c-3da2f64ad9d5

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_c3.hex_9e.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_mul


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
theorem _root_.solution {a b : T.B} (ha : T.ConvAll a) (hb : T.ConvAll b) :
    T.tildeOf (a * b) (ha.mul hb) = T.tildeOf a ha * T.tildeOf b hb := by
  rw [tildeOf, tildeOf, tildeOf, ofAll_mul, map_mul]
end GroundTheory.PAdicHodge.TeichLift
