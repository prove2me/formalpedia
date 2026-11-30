-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_toAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:47:55.899401+00:00
-- url     : https://prove2.me/submissions/bc036ad1-2225-45fa-a377-a6cea0b548d0

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_18.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coeAnn
import Theorems.hex_0d.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annNorm
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe
import Theorems.hex_40.hex_c9.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_toAnn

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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (r : AnnRad ρ0 σ0) (x : T.RobbaExt ρ0) :
    T.annNorm ρ0 σ0 r (T.toAnn ρ0 σ0 x) = T.extNorm ρ0 (annIoc r) x :=
  Completion.induction_on x
    (isClosed_eq ((T.continuous_annNorm r).comp T.continuous_toAnn) (T.continuous_extNorm _))
    fun b => by rw [toAnn_coe, annNorm_coeAnn, extNorm_coe]; rfl
end GroundTheory.PAdicHodge.TeichLift
