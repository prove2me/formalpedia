-- Prove2me | solution 1 for GroundTheory.PAdicHodge.le_fwdConst
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:01:37.474154+00:00
-- url     : https://prove2.me/submissions/c0cab946-04a0-45a7-891c-ee7558d662a8

import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (k : ℕ) :
    ρ ^ (-((c * k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (q ^ k - 1) ≤ fwdConst q c ρ  := by
  have key : ∀ (A θ : ℝ) (Q : ℕ), 0 ≤ A → 0 ≤ θ → θ < 1 → 2 ≤ Q →
      Tendsto (fun k : ℕ => A ^ k * θ ^ (Q ^ k - 1)) atTop (𝓝 0) := by
    intro A θ Q hA hθ0 hθ1 hQ
    have hQk : ∀ k : ℕ, 2 ^ k ≤ Q ^ k := fun k => Nat.pow_le_pow_left hQ k
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← hA0, zero_pow (by omega), zero_mul]
    rcases eq_or_lt_of_le hθ0 with hθz | hθpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h1 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have h2 : Q ^ k - 1 ≠ 0 := by have := hQk k; omega
      rw [← hθz, zero_pow h2, mul_zero]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / A by positivity) hθ1
    have hr : A * θ ^ N < 1 := by
      have := (lt_div_iff₀ hApos).mp hN
      linarith
    have h1 : Tendsto (fun k : ℕ => (A * θ ^ N) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
    have h3 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
    have h4 : ∀ᶠ k : ℕ in atTop, ((k : ℝ) ^ 1 / 2 ^ k) < 1 / ((N : ℝ) + 1) :=
      h3.eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ k : ℕ in atTop, N * k ≤ Q ^ k - 1 := by
      filter_upwards [h4] with k hk
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hk
      have h5 : k * (N + 1) < 2 ^ k := by
        have : ((k : ℝ) * ((N : ℝ) + 1)) < 2 ^ k := by simpa using hk
        exact_mod_cast this
      have h6 : N * k < 2 ^ k := lt_of_le_of_lt (by nlinarith) h5
      exact Nat.le_sub_one_of_lt (lt_of_lt_of_le h6 (hQk k))
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h1
    filter_upwards [h2] with k hk
    calc A ^ k * θ ^ (Q ^ k - 1) ≤ A ^ k * θ ^ (N * k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le hk) (by positivity)
      _ = (A * θ ^ N) ^ k := by rw [mul_pow, ← pow_mul]
  have e : ∀ k : ℕ, ρ ^ (-((c * k : ℕ) : ℤ)) = (ρ ^ (-(c : ℤ))) ^ k := by
    intro k
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  have hT : Tendsto (fun k : ℕ => ρ ^ (-((c * k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (q ^ k - 1)) atTop (𝓝 0) :=
    (key (ρ ^ (-(c : ℤ))) (1 / 2) q (zpow_nonneg hρ0.le _) (by norm_num) (by norm_num) hq).congr
      (fun k => by rw [e k])
  unfold fwdConst
  exact le_ciSup hT.bddAbove_range k

