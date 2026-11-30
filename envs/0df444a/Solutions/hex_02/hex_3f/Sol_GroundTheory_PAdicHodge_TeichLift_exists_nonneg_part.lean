-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_nonneg_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:36.909362+00:00
-- url     : https://prove2.me/submissions/5889adb0-305d-4c0c-86ca-8d066e0c40b0

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_3f.hex_d8.Thm_GroundTheory_PAdicHodge_TeichLift_sub_partialSum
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (b : T.B) : ∃ X : Γ,
    (∀ k : ℤ, 0 ≤ k → T.zcoeff X k = T.coeffB b k) ∧
    (∀ k : ℤ, k < 0 → T.coeffB (b - algebraMap Γ T.B X) k = T.coeffB b k) ∧
    (∀ k : ℤ, 0 ≤ k → T.coeffB (b - algebraMap Γ T.B X) k = 0) := by
  obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj T.π b
  have hsub : (b - algebraMap Γ T.B (T.tail^[N] x)) * algebraMap Γ T.B T.π ^ N =
      algebraMap Γ T.B (T.partialSum x N) := by
    have h2 := T.sub_partialSum x N
    rw [sub_mul, hx, ← map_pow, ← map_mul, ← map_sub, mul_comm (T.tail^[N] x), ← h2,
      sub_sub_cancel]
  refine ⟨T.tail^[N] x, ?_, ?_, ?_⟩
  · intro k hk
    lift k to ℕ using hk
    rw [T.coeffB_eq hx, zcoeff_natCast]
    show T.coeff (T.tail^[N] x) k = T.zcoeff x ((k : ℤ) + N)
    rw [show ((k : ℤ) + N) = ((k + N : ℕ) : ℤ) by push_cast; ring, zcoeff_natCast, coeff_tail_iterate]
  · intro k hk
    rw [T.coeffB_eq hsub, T.coeffB_eq hx]
    rcases lt_or_ge (k + N) 0 with h | h
    · simp only
      rw [T.zcoeff_of_neg _ h, T.zcoeff_of_neg _ h]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k + N = m := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      simp only [hm, zcoeff_natCast, partialSum, coeff_finSum]
      rw [if_pos (by omega)]
  · intro k hk
    rw [T.coeffB_eq hsub]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k + N = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    simp only [hm, zcoeff_natCast, partialSum, coeff_finSum]
    rw [if_neg (by omega)]
end GroundTheory.PAdicHodge.TeichLift
