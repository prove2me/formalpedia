-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:58.084585+00:00
-- url     : https://prove2.me/submissions/66a568ed-665f-4baf-9b34-5d1a8c8413a8

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_c4.hex_ea.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif____0_16ac897bd48a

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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.DMTeich.FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)
namespace GroundTheory.PAdicHodge.DMTeich.FixedUnif
theorem _root_.solution : F.toB U.ϖ = U.ϖ := by rw [ϖ, TeichFrob.toB_algebraMap, U.φ_ϖ0]
end GroundTheory.PAdicHodge.DMTeich.FixedUnif
