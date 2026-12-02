-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwdSum_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:03.833922+00:00
-- url     : https://prove2.me/submissions/18ca972d-f13d-4420-bd46-b6a082aa7e2b

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_9f.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_finsetSum_le
import Theorems.hex_42.hex_d1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_fwd_iterate_le
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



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
    (hw : ∀ n, ‖T.coeffB w n‖ ≤ θ) {K K' : ℕ} (hKK' : K ≤ K') {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, K ≤ k → ρ ^ (-((c * k : ℕ) : ℤ)) * θ ^ ((p ^ F.a) ^ k - 1) *
      gaussNorm (T.coeffB w) ρ ≤ M) :
    ConvergesAt (T.coeffB (F.fwdSum c w K' - F.fwdSum c w K)) ρ ∧
      gaussNorm (T.coeffB (F.fwdSum c w K' - F.fwdSum c w K)) ρ ≤ M := by
  have e : F.fwdSum c w K' - F.fwdSum c w K = -∑ k ∈ Finset.Ico K K', (F.fwd c)^[k] w := by
    simp only [fwdSum, Finset.sum_Ico_eq_sub _ hKK']; ring
  rw [e]
  obtain ⟨h1, h2⟩ := T.gaussNorm_finsetSum_le (Finset.Ico K K') (fun k => (F.fwd c)^[k] w) hρ0 hρ1 hM
    fun k hk => by
      obtain ⟨h3, h4⟩ := F.gaussNorm_fwd_iterate_le c hθ0 hw k hρ0 hρ1
      exact ⟨h3, h4.trans (h k (Finset.mem_Ico.1 hk).1)⟩
  obtain ⟨h5, h6⟩ := T.convergesAt_coeffB_neg hρ0 hρ1 h1
  exact ⟨h5, h6 ▸ h2⟩
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
