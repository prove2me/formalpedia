-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_4_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T04:44:13.903099+00:00
-- url     : https://prove2.me/submissions/feefe8a1-b3df-45f3-b8a6-7597c6561b14

import Theorems.hex_fc.hex_a2.Thm_RamanujanLostNotebook_PartIV_theorem_4_5_1

set_option autoImplicit false

open RamanujanLostNotebook.PartIV

section Entry451aHelpers

private lemma h1_two_sided_bounds :
    (1 / 100 : ℝ) < Real.exp 6 / Real.pi ^ (3 : ℕ) - 13 ∧
    Real.exp 6 / Real.pi ^ (3 : ℕ) - 13 < (1 / 30 : ℝ) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi3_pos : (0 : ℝ) < Real.pi ^ (3 : ℕ) := by positivity
  have hexp6 : Real.exp 6 = Real.exp 1 ^ (6 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp6]
  constructor
  · have hlt : (13 + 1 / 100 : ℝ) * Real.pi ^ (3 : ℕ) < Real.exp 1 ^ (6 : ℕ) := by
      calc (13 + 1 / 100 : ℝ) * Real.pi ^ (3 : ℕ)
          < (13 + 1 / 100 : ℝ) * (3.141593 : ℝ) ^ (3 : ℕ) := by gcongr
        _ < (2.7182818283 : ℝ) ^ (6 : ℕ) := by norm_num
        _ < Real.exp 1 ^ (6 : ℕ) := by gcongr
    have hdiv : (13 + 1 / 100 : ℝ) < Real.exp 1 ^ (6 : ℕ) / Real.pi ^ (3 : ℕ) :=
      (lt_div_iff₀ hpi3_pos).mpr hlt
    linarith
  · have hlt : Real.exp 1 ^ (6 : ℕ) < (13 + 1 / 30 : ℝ) * Real.pi ^ (3 : ℕ) := by
      calc Real.exp 1 ^ (6 : ℕ)
          < (2.7182818286 : ℝ) ^ (6 : ℕ) := by gcongr
        _ < (13 + 1 / 30 : ℝ) * (3.141592 : ℝ) ^ (3 : ℕ) := by norm_num
        _ < (13 + 1 / 30 : ℝ) * Real.pi ^ (3 : ℕ) := by gcongr
    have hdiv : Real.exp 1 ^ (6 : ℕ) / Real.pi ^ (3 : ℕ) < (13 + 1 / 30 : ℝ) :=
      (div_lt_iff₀ hpi3_pos).mpr hlt
    linarith

private lemma ramanujanGammaH_two_sided {x : ℝ} (hx : 1 ≤ x) :
    (1 / 100 : ℝ) < ramanujanGammaH x ∧ ramanujanGammaH x < (1 / 30 : ℝ) := by
  have ⟨_, h1_eq, himg⟩ := theorem_4_5_1
  have ⟨hc_lo, hc_hi⟩ := h1_two_sided_bounds
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · rw [h1_eq]
    exact ⟨hc_lo, hc_hi⟩
  · have hmem : ramanujanGammaH x ∈ ramanujanGammaH '' Set.Ioi 1 :=
      ⟨x, hx_gt, rfl⟩
    rw [himg] at hmem
    exact ⟨lt_trans hc_lo hmem.1, hmem.2⟩

end Entry451aHelpers

theorem solution (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt Real.pi * (x / Real.exp 1) ^ x *
        (8 * x ^ (3 : ℕ) + 4 * x ^ (2 : ℕ) + x + 1 / 100) ^ ((1 : ℝ) / 6) <
      Real.Gamma (x + 1) ∧
    Real.Gamma (x + 1) <
      Real.sqrt Real.pi * (x / Real.exp 1) ^ x *
        (8 * x ^ (3 : ℕ) + 4 * x ^ (2 : ℕ) + x + 1 / 30) ^ ((1 : ℝ) / 6) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi_sqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG_pos : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hex_pos : 0 < Real.exp 1 / x := div_pos he_pos hx_pos
  have hxe_pos : 0 < x / Real.exp 1 := div_pos hx_pos he_pos
  have ⟨hh_lo, hh_hi⟩ := ramanujanGammaH_two_sided hx
  dsimp [ramanujanGammaH] at hh_lo hh_hi
  set A : ℝ := (Real.exp 1 / x) ^ x * Real.Gamma (1 + x) / Real.sqrt Real.pi
  set P : ℝ := 8 * x ^ (3 : ℕ) + 4 * x ^ (2 : ℕ) + x
  have hA_pos : 0 < A := by
    dsimp [A]
    have hrp : 0 < (Real.exp 1 / x) ^ x := Real.rpow_pos_of_pos hex_pos x
    positivity
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hA6_lo : P + 1 / 100 < A ^ (6 : ℕ) := by linarith
  have hA6_hi : A ^ (6 : ℕ) < P + 1 / 30 := by linarith
  have hA6_rpow : (A ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = A := by
    rw [← Real.rpow_natCast A 6, ← Real.rpow_mul hA_pos.le,
      show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one]
  have hrpow_lo : (P + 1 / 100) ^ ((1 : ℝ) / 6) < A := by
    have h := Real.rpow_lt_rpow (by positivity) hA6_lo (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)
    rwa [hA6_rpow] at h
  have hrpow_hi : A < (P + 1 / 30) ^ ((1 : ℝ) / 6) := by
    have h := Real.rpow_lt_rpow (by positivity) hA6_hi (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)
    rwa [hA6_rpow] at h
  set C : ℝ := Real.sqrt Real.pi * (x / Real.exp 1) ^ x
  have hC_pos : 0 < C := by
    dsimp [C]
    have hrp : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos hxe_pos x
    positivity
  have hCA : C * A = Real.Gamma (x + 1) := by
    dsimp [C, A]
    have hex_rpow_ne : (Real.exp 1) ^ x ≠ 0 := (Real.rpow_pos_of_pos he_pos x).ne'
    have hxx_rpow_ne : x ^ x ≠ 0 := (Real.rpow_pos_of_pos hx_pos x).ne'
    rw [Real.div_rpow hx_pos.le he_pos.le x,
      Real.div_rpow he_pos.le hx_pos.le x,
      show 1 + x = x + 1 by ring]
    field_simp [hpi_sqrt_pos.ne', hex_rpow_ne, hxx_rpow_ne]
  constructor
  · have hm := mul_lt_mul_of_pos_left hrpow_lo hC_pos
    rwa [hCA] at hm
  · have hm := mul_lt_mul_of_pos_left hrpow_hi hC_pos
    rwa [hCA] at hm
