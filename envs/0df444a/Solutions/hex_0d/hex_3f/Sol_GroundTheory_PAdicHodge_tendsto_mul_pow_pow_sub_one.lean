-- Prove2me | solution 1 for GroundTheory.PAdicHodge.tendsto_mul_pow_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:58:37.993555+00:00
-- url     : https://prove2.me/submissions/2f73d106-8b57-438c-80b5-343cba0355f2

import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
theorem aux_sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ 2 k]; nlinarith
end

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
theorem _root_.solution {A θ : ℝ} (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {Q : ℕ}
    (hQ : 2 ≤ Q) : Tendsto (fun k : ℕ => A ^ k * θ ^ (Q ^ k - 1)) atTop (𝓝 0)  := by
  rcases hA.eq_or_lt with rfl | hApos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simp [zero_pow (by omega : k ≠ 0)]
  rcases hθ0.eq_or_lt with rfl | hθpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have : 1 ≤ Q ^ k - 1 := by
      have : 2 ≤ Q ^ k := le_trans hQ (Nat.le_self_pow (by omega) Q)
      omega
    simp [zero_pow (by omega : Q ^ k - 1 ≠ 0)]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hApos) hθ1
  have hr : A * θ ^ N < 1 := by
    have := mul_lt_mul_of_pos_left hN hApos
    rwa [mul_one_div_cancel hApos.ne'] at this
  have hr0 : 0 ≤ A * θ ^ N := by positivity
  refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr)
  · exact Filter.Eventually.of_forall (fun k => by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (N + 4)] with k hk
    have h1 : N * k ≤ Q ^ k - 1 := by
      have h2 := aux_sq_le_two_pow k (by omega)
      have h3 : 2 ^ k ≤ Q ^ k := Nat.pow_le_pow_left hQ k
      have h4 : (N + 1) * k ≤ k ^ 2 := by nlinarith
      have h5 : 1 ≤ k := by omega
      nlinarith [Nat.sub_add_cancel (show 1 ≤ Q ^ k by nlinarith)]
    calc A ^ k * θ ^ (Q ^ k - 1) ≤ A ^ k * θ ^ (N * k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le h1) (by positivity)
      _ = (A * θ ^ N) ^ k := by rw [mul_pow, ← pow_mul]

