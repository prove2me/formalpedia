-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.phiSeq_sub_spreadSeq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:35:49.347588+00:00
-- url     : https://prove2.me/submissions/2a8529ee-7fa8-4a5f-815d-96582c969869

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (m : ℤ) :
    ‖F.phiSeq f m - F.spreadSeq f m‖ * ρ ^ m ≤ F.δ ρ * gaussNorm f (ρ ^ F.q) := by
  have hρ : 0 < ρ := F.r₀_pos.trans_le h1
  have hρm : 0 < ρ ^ m := zpow_pos hρ m
  have hs2 : Summable fun n => F.σ (f n) * (Pi.single ((F.q : ℤ) * n) (1 : K) : ℤ → K) m := by
    refine summable_of_hasFiniteSupport ((Set.finite_singleton (m / F.q)).subset fun n hn => ?_)
    by_contra hne
    apply hn
    have : m ≠ (F.q : ℤ) * n := by
      rintro rfl
      apply hne
      simp [Int.mul_ediv_cancel_left _ (show (F.q : ℤ) ≠ 0 by exact_mod_cast F.q_pos.ne')]
    simp [this]
  unfold phiSeq spreadSeq
  rw [← (summable_phi_term h1 h2 hf m).tsum_sub hs2, ← le_div_iff₀ hρm]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (δ_nonneg hρ) (gaussNorm_nonneg (by positivity))) hρm.le) fun n => ?_
  rw [le_div_iff₀ hρm, ← mul_sub, norm_mul, F.norm_σ, mul_assoc]
  have hd := (U_spec h1 h2 n).2
  have hdc : ConvergesAt (F.U n - Pi.single ((F.q : ℤ) * n) 1) ρ :=
    (convergesAt_U h1 h2 n).sub hρ (convergesAt_single _ _ _)
  calc ‖f n‖ * (‖F.U n m - (Pi.single ((F.q : ℤ) * n) (1 : K) : ℤ → K) m‖ * ρ ^ m)
      ≤ ‖f n‖ * (F.δ ρ * (ρ ^ F.q) ^ n) :=
        mul_le_mul_of_nonneg_left ((hdc.le_gaussNorm m).trans hd) (norm_nonneg _)
    _ = F.δ ρ * (‖f n‖ * (ρ ^ F.q) ^ n) := by ring
    _ ≤ F.δ ρ * gaussNorm f (ρ ^ F.q) :=
        mul_le_mul_of_nonneg_left (hf.le_gaussNorm n) (δ_nonneg hρ)
end GroundTheory.PAdicHodge.FrobeniusLift
