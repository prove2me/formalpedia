-- Prove2me | solution 2 for GroundTheory.PAdicHodge.tendsto_mul_pow_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:04:11.942145+00:00
-- url     : https://prove2.me/submissions/b0b0e0e2-3f85-40ea-b2a4-856dbfcef3bd

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
namespace GroundTheory.PAdicHodge
theorem _root_.solution {A θ : ℝ} (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {Q : ℕ}
    (hQ : 2 ≤ Q) : Tendsto (fun k : ℕ => A ^ k * θ ^ (Q ^ k - 1)) atTop (𝓝 0) := by
  have hQ1 : 1 < Q := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, A * θ ^ Q ^ j ≤ 1 / 2 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul A
    rw [mul_zero] at h1
    obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ⟨j, le_trans ?_ hj⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le
      (Nat.lt_pow_self hQ1).le) hA
  set B := A * θ ^ Q ^ j
  have hB0 : 0 ≤ B := by positivity
  have hlim : Tendsto (fun k : ℕ => A ^ j * (1 / 2 : ℝ) ^ (k - j)) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k - j)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat j)
    simpa using this.const_mul (A ^ j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [eventually_ge_atTop j] with k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hexp : Q ^ j * d ≤ Q ^ (j + d) - 1 := by
    have h1 : d + 1 ≤ Q ^ d := Nat.lt_pow_self hQ1
    have h2 : 1 ≤ Q ^ j := Nat.one_le_pow _ _ (by omega)
    rw [pow_add]
    have : Q ^ j * (d + 1) ≤ Q ^ j * Q ^ d := Nat.mul_le_mul_left _ h1
    rw [mul_add, mul_one] at this
    omega
  calc A ^ (j + d) * θ ^ (Q ^ (j + d) - 1) ≤ A ^ (j + d) * θ ^ (Q ^ j * d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le hexp) (by positivity)
    _ = A ^ j * B ^ d := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ A ^ j * (1 / 2) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hj d) (by positivity)
    _ = A ^ j * (1 / 2) ^ (j + d - j) := by rw [Nat.add_sub_cancel_left]
end GroundTheory.PAdicHodge
