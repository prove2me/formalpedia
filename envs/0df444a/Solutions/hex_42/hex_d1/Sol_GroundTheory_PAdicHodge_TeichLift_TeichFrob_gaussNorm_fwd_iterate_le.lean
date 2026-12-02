-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwd_iterate_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:26.472971+00:00
-- url     : https://prove2.me/submissions/470ad076-828a-451d-be6c-6c35a95f947f

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_d1.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_norm_coeffB_le
import Theorems.hex_62.hex_63.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_toB_iterate_le
import Theorems.hex_f7.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_fwd_iterate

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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (c : ℕ) {w : T.B} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hw : ∀ n, ‖T.coeffB w n‖ ≤ θ) (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ConvergesAt (T.coeffB ((F.fwd c)^[k] w)) ρ ∧
      gaussNorm (T.coeffB ((F.fwd c)^[k] w)) ρ ≤
        ρ ^ (-((c * k : ℕ) : ℤ)) * θ ^ ((p ^ F.a) ^ k - 1) * gaussNorm (T.coeffB w) ρ := by
  obtain ⟨h1, h2⟩ := F.gaussNorm_fwd_iterate c
    (fun σ hσ0 hσ1 => T.convergesAt_of_norm_coeffB_le hθ0 hw hσ0 hσ1) k ρ hρ0 hρ1
  refine ⟨h1, ?_⟩
  rw [h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.gaussNorm_toB_iterate_le hθ0 hw k hρ0 hρ1).2
    (zpow_pos hρ0 _).le
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
