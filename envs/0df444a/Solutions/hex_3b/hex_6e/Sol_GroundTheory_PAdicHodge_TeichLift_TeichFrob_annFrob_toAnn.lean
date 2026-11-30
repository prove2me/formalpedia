-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.annFrob_toAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:42:57.818219+00:00
-- url     : https://prove2.me/submissions/b82a34a4-4f7f-45d0-8e02-41900e9f2574

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe
import Theorems.hex_40.hex_c9.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_toAnn
import Theorems.hex_70.hex_f4.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_annFrob
import Theorems.hex_d9.hex_7c.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annFrob_coeAnn
import Theorems.hex_b8.hex_15.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrob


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (x : T.RobbaExt ρ0) :
    F.annFrob (T.toAnn ρ0 σ0 x) = T.toAnn (F.powRadius ρ0) (F.powRad σ0) (F.extFrob ρ0 x) :=
  Completion.induction_on x
    (isClosed_eq (F.continuous_annFrob.comp T.continuous_toAnn)
      (T.continuous_toAnn.comp (F.continuous_extFrob ρ0)))
    fun b => by rw [toAnn_coe, annFrob_coeAnn, extFrob_coe, toAnn_coe]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
