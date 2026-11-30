-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:43.25962+00:00
-- url     : https://prove2.me/submissions/feb415f6-d805-48ff-ab3f-0ee7ae9d9a88

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_e9.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_invSelf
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
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (i : ℤ) : T.ConvAll (T.πB ^ i) := by
  have hinv : (T.πB)⁻¹ = IsLocalization.Away.invSelf T.π :=
    inv_eq_of_mul_eq_one_right (IsLocalization.Away.mul_invSelf T.π)
  have hc : T.ConvAll (IsLocalization.Away.invSelf T.π) := fun ρ _ _ => by
    rw [T.coeffB_invSelf]; exact convergesAt_pi_single _ _ _
  have hpow : ∀ n : ℕ, T.ConvAll ((IsLocalization.Away.invSelf T.π) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      simpa using (convAll_π_pow (T := T) 0)
    | succ n ih => rw [pow_succ]; exact ih.mul hc
  rcases i with n | n
  · simpa [zpow_natCast] using (convAll_π_pow (T := T) n)
  · rw [zpow_negSucc, ← inv_pow, hinv]; exact hpow _
end GroundTheory.PAdicHodge.TeichLift
