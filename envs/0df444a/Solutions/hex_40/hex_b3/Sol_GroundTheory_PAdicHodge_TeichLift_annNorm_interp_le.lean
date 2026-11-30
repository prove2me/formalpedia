-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_interp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:34.477232+00:00
-- url     : https://prove2.me/submissions/5c3bcaae-2087-4126-96e1-332f28888b5c

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_91.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coe
import Theorems.hex_0d.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annNorm
import Theorems.hex_66.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_interp_le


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
theorem _root_.solution (r₁ r₂ r : AnnRad ρ0 σ0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : (r : ℝ) = (r₁ : ℝ) ^ (1 - t) * (r₂ : ℝ) ^ t) (x : T.Ann ρ0 σ0) :
    T.annNorm ρ0 σ0 r x ≤ T.annNorm ρ0 σ0 r₁ x ^ (1 - t) * T.annNorm ρ0 σ0 r₂ x ^ t :=
  Completion.induction_on x
    (isClosed_le (T.continuous_annNorm r)
      (((T.continuous_annNorm r₁).rpow_const fun _ => Or.inr (by linarith)).mul
        ((T.continuous_annNorm r₂).rpow_const fun _ => Or.inr ht0)))
    fun b => by
      rw [annNorm_coe, annNorm_coe, annNorm_coe, hr]
      exact gaussNorm_interp_le (σ0.2.1.trans_le r₁.2.1) (σ0.2.1.trans_le r₂.2.1)
        (T.convergesAt_coreVal b r₁) (T.convergesAt_coreVal b r₂) ht0 ht1
end GroundTheory.PAdicHodge.TeichLift
