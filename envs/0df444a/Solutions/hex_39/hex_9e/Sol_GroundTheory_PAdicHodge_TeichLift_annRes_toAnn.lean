-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annRes_toAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:19.059959+00:00
-- url     : https://prove2.me/submissions/f625901e-9247-488c-abd6-94806b878050

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe
import Theorems.hex_40.hex_c9.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_toAnn
import Theorems.hex_5e.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annRes
import Theorems.hex_ca.hex_4a.Thm_GroundTheory_PAdicHodge_TeichLift_annRes_coeAnn
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res
import Theorems.hex_c6.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_res_coe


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
variable {ρ1 : Set.Ioo (0 : ℝ) 1} (σ1 : Set.Ioc (0 : ℝ) ρ1) (h : (ρ1 : ℝ) ≤ ρ0)
variable {σ1} (hσ : (σ0 : ℝ) ≤ σ1)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) :
    T.annRes h hσ (T.toAnn ρ0 σ0 x) = T.toAnn ρ1 σ1 (T.res h x) :=
  Completion.induction_on x
    (isClosed_eq ((T.continuous_annRes h hσ).comp T.continuous_toAnn)
      (T.continuous_toAnn.comp (T.continuous_res h)))
    fun b => by rw [toAnn_coe, annRes_coeAnn, res_coe, toAnn_coe]
end GroundTheory.PAdicHodge.TeichLift
