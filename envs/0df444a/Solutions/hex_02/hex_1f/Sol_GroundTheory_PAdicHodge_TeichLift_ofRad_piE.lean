-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ofRad_piE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:57:57.554421+00:00
-- url     : https://prove2.me/submissions/04581928-46ac-4c5b-9702-9c09d4776cdb

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_1b.hex_d2.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_apply
import Theorems.hex_9b.hex_84.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_algebraMap___mem_Econ_e50aaa839a7f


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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (σ : Set.Ioo (0 : ℝ) 1) : T.ofRad σ (T.piE σ) = T.πTilde :=
  (T.edagToTilde_apply (T.algebraMap_π_mem_Econ σ)).symm
end GroundTheory.PAdicHodge.TeichLift
