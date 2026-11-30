-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichIso___teich_ea1fffef6204
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:19:11.49094+00:00
-- url     : https://prove2.me/submissions/806afd4a-7619-4817-8eec-8cc8d8089df5

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift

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
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T}
variable (G : T.TeichIso)
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution (c : L) : G.ψ (T.teich c) = T.teich (G.g c) :=
  T.map_teich G.ψ.toRingHom G.g.toRingHom (fun x => G.red_ψ x) c
end GroundTheory.PAdicHodge.TeichLift.TeichIso
