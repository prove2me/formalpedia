-- Prove2me | solution 1 for SensitivityCampaign.reach_2144008714
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:12:58.814567+00:00
-- url     : https://prove2.me/submissions/5c75318f-8fcd-4746-8f0f-2eb294c5ac88
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Theorems.hex_06.hex_de.Thm_SensitivityCampaign_finite_certificate
import Theorems.hex_ca.hex_3f.Thm_SensitivityCampaign_twelve_rank_growth
open OAI.Paper320
open Real
private lemma loggap :
    0 < log 1554399962683452935 - 2.144008714 * log 305376912 := by
  have two := Real.log_div_le_sum_range_add (x := (1:ℝ)/3) (by norm_num) (by norm_num) 12
  have hb := Real.sum_range_le_log_div (x := ((1554399962683452935:ℝ)-2^60)/(1554399962683452935+2^60))
    (by norm_num) (by norm_num) 8
  have hr := Real.log_div_le_sum_range_add (x := ((305376912:ℝ)-2^28)/(305376912+2^28))
    (by norm_num) (by norm_num) 7
  have hx (x y : ℝ) (h : 0 < x) (h' : 0 < y) : (1+(x-y)/(x+y))/(1-(x-y)/(x+y)) = x/y := by
    have hh : 1-(x-y)/(x+y) = 2*y/(x+y) := by field_simp;ring
    rw [hh]
    field_simp
    ring
  rw [hx _ _ (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hb hr
  norm_num [Finset.sum_range_succ] at hb hr two
  linarith only [hb,hr,two]

private lemma threshold (C : ℕ) (hc : 1 ≤ C) :
    ∃ t : ℕ, 1 < C * 305376912^t ∧ 1 < 1554399962683452935^t ∧
      (((C * 305376912^t:ℕ):ℝ) ^ (2.144008714:ℝ) ≤ ((1554399962683452935^t:ℕ):ℝ)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt
    (2.144008714 * log C / (log 1554399962683452935 - 2.144008714 * log 305376912))
  have h := (div_lt_iff₀ loggap).mp hj
  have h1 : 1 < 305376912^(j+1) := one_lt_pow₀ (by decide : 1 < (305376912:ℕ)) (by omega)
  refine ⟨j+1,lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ hc),
    one_lt_pow₀ (by decide) (by omega),?_⟩
  have cp : (0:ℝ) < C := by exact_mod_cast hc
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [h,loggap]

theorem solution : SensitivityCampaign.AchievesExponent (2.144008714 : ℝ) := by
  have h := SensitivityCampaign.twelve_rank_growth
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨t,hA,hB,hpow⟩ := threshold C hC
  obtain ⟨n,f,x,hs,hb⟩ := hf t
  exact SensitivityCampaign.finite_certificate f x _ _ _ hA hB (by norm_num) hs hb hpow
