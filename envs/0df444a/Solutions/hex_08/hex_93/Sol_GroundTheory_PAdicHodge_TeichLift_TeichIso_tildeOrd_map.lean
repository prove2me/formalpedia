-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.tildeOrd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:30:52.203999+00:00
-- url     : https://prove2.me/submissions/8c241d1c-d7cf-4923-8a97-aec4efdc4b6a

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Theorems.hex_61.hex_07.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_ordB_toB
import Theorems.hex_40.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_edagEquiv_apply
import Theorems.hex_c0.hex_2f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_tildeMap_edagToTilde
import Theorems.hex_87.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagEquiv_apply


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
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution [CompleteSpace L] (x : T.RobbaTildeˣ) :
    T.tildeOrd (Units.map (G.tildeMap : T.RobbaTilde →* T.RobbaTilde) x) = T.tildeOrd x := by
  rw [T.tildeOrd_eq (b := G.edagEquiv (T.unitPre x)) (by
    rw [← G.tildeMap_edagToTilde, T.unitPre_spec]; rfl), G.edagEquiv_apply, G.ordB_toB]
  rfl
end GroundTheory.PAdicHodge.TeichLift.TeichIso
