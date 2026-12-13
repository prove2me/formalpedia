-- Prove2me | Definitions.hex_d6.hex_41.Def_TG28e2
-- name    : TG28e2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T08:00:21.078734+00:00
-- url     : https://prove2.me/theorems/d641dce2-fca2-5ffc-8245-42ec1020cb56
-- title:
--   Type I port chunk TG28e2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG28e2
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_6a.hex_05.Def_TG28e1
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem bound_4_41_first {T U : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : 1 ≤ q) (hqT : (q : ℝ) ≤ T / 6)
    (hU1 : 0.1924 * (T * √T) ≤ U) (hU2 : U ≤ 0.0786 * T ^ 2) :
    bound_4_41 (T ^ 3) q U ≤ 0.0139 * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  set S := √T with hS
  have hS0 : 2449 ≤ S := sqrt_ge_2449 hT
  have hTS : T = S ^ 2 := (Real.sq_sqrt hT0.le).symm
  have hlogT := log_le_sqrt_mul hT
  rw [← hS] at hlogT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
  obtain ⟨hc2a, hc2b⟩ := c₂_bounds
  obtain ⟨hc0a, hc0b⟩ := sqrt_c₀_bounds
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have hη := eta2'L1_le
  have hη0 := eta2'L1_pos
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hx : T ^ 3 = S ^ 6 := by rw [hTS]; ring
  have hTS3 : T * √T = S ^ 3 := by rw [← hS, hTS]; ring
  rw [hTS3] at hU1
  replace hU2 : U ≤ 0.0786 * S ^ 4 := by
    calc U ≤ 0.0786 * T ^ 2 := hU2
      _ = 0.0786 * S ^ 4 := by rw [hTS]; ring
  replace hqT : (q : ℝ) ≤ S ^ 2 / 6 := by rw [← hTS]; exact hqT
  have hS5 : T ^ 2 * √T = S ^ 5 := by rw [← hS, hTS]; ring
  rw [hS5]
  unfold bound_4_41
  simp only []
  rw [hx]
  have hlogT' : Real.log (S ^ 2) ≤ 0.0298 * S := by rw [← hTS]; exact hlogT
  have hlogS : Real.log S ≤ 0.0149 * S := by
    rw [Real.log_pow] at hlogT'; push_cast at hlogT'; linarith
  have hS0' : 0 < S := by linarith
  -- `c₁ ≤ 1.0000001`.
  set c₁ := 1 + eta2'L1 / (S ^ 6 / U) with hc₁
  have hc1 : 1 ≤ c₁ := by have : 0 ≤ eta2'L1 / (S ^ 6 / U) := by positivity
                          linarith
  have hc1' : c₁ ≤ 1.0000001 := by
    have : eta2'L1 / (S ^ 6 / U) ≤ 1e-7 := by
      rw [div_le_iff₀ (by positivity)]
      have : S ^ 6 / U ≥ 12.72 * S ^ 2 := by
        rw [ge_iff_le, le_div_iff₀ hU0]
        have : 12.72 * S ^ 2 * U ≤ 12.72 * S ^ 2 * (0.0786 * S ^ 4) := by gcongr
        nlinarith [pow_pos hS0' 6]
      nlinarith [pow_pos hS0' 2]
    linarith
  have hsq1 : √(c₀ * c₁) ≤ 5.657 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hc0v : c₀ = 32 := rfl
    nlinarith
  have hA : 2 * √(c₀ * c₁) / π ≤ 3.6015 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hA0 : 0 ≤ 2 * √(c₀ * c₁) / π := by positivity
  have hta := b441_ta hS0 hlogS hU0 hU1 hU2 hc1 hc1'
  have htb := b441_tb (c₁ := c₁) hS0 hU0 hU2 hq1 hqT hc2a
  have htc := b441_tc hS0 hlogS hU0 hU2 hq1 hqT hη hη0 hc1 hc1' hlogT' hc2a hc2b
  have htd := b441_td hS0 hlogS hc1 hc1' hc2a hc2b
  have hte := b441_te hS0 hlogS hc2a hc2b
  have hS5n : 0 ≤ S ^ 5 := by positivity
  linarith [hS5n]

end TernaryGoldbach.MinorArcs


