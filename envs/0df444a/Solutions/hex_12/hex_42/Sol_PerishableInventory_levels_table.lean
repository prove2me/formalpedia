-- Prove2me | solution 1 for PerishableInventory.levels_table
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:06:38.368428+00:00
-- url     : https://prove2.me/submissions/7ba981e6-c52b-45d3-acf8-0654ddd289a1

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_92.hex_75.Thm_PerishableInventory_menu_factor_doubling_and_rate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace LevelsTableAux

lemma neglog_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    -Real.log (1 - x) ≤ (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.1 h).1
  linarith

lemma le_neglog {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ -Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.1 h).2
  linarith

lemma exp_div_pow {m : ℝ} (hm : 0 < m) {K : ℕ} (hK : K ≠ 0) :
    Real.exp (Real.log m / K) ^ K = m := by
  rw [← Real.exp_nat_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK
  have : (K : ℝ) * (Real.log m / K) = Real.log m := by field_simp
  rw [this, Real.exp_log hm]

lemma mf_le_of {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K) {cL aU LU γ : ℝ} (hcL : 0 < cL)
    (hc : cL ≤ Real.log m) (haU : (m : ℝ) ≤ aU ^ K) (haUm : aU < m) (haU1 : 1 ≤ aU)
    (hLU : -Real.log (1 - (aU - 1) / ((m : ℝ) - 1)) ≤ LU)
    (hfin : ((m : ℝ) - 1) * K / cL * LU ≤ γ) :
    menuFactor m K ≤ γ := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
  have hKne : K ≠ 0 := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hc0 : 0 < Real.log m := Real.log_pos hm1
  have hapow : Real.exp (Real.log m / K) ^ K = m := exp_div_pow hmpos hKne
  have ha0 : 0 < Real.exp (Real.log m / K) := Real.exp_pos _
  have ha1 : 1 ≤ Real.exp (Real.log m / K) :=
    Real.one_le_exp (div_nonneg hc0.le hKpos.le)
  have haaU : Real.exp (Real.log m / K) ≤ aU := by
    rw [← pow_le_pow_iff_left₀ ha0.le (by linarith) hKne, hapow]; exact haU
  have hden : 0 < (m : ℝ) - aU := by linarith
  have hden' : 0 < (m : ℝ) - Real.exp (Real.log m / K) := by linarith
  have e : 1 - (aU - 1) / ((m : ℝ) - 1) = ((m : ℝ) - aU) / ((m : ℝ) - 1) := by
    rw [eq_div_iff hm1', sub_mul, div_mul_cancel₀ _ hm1']; ring
  rw [e, ← Real.log_inv, inv_div] at hLU
  have hL : Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp (Real.log m / K))) ≤ LU :=
    le_trans (Real.log_le_log (div_pos (by linarith) hden')
      (div_le_div_of_nonneg_left (by linarith) hden (by linarith))) hLU
  have hL0 : 0 ≤ Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp (Real.log m / K))) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hden']; linarith
  have hnum : 0 ≤ ((m : ℝ) - 1) * K := mul_nonneg (by linarith) hKpos.le
  have h1 : ((m : ℝ) - 1) * K / Real.log m ≤ ((m : ℝ) - 1) * K / cL :=
    div_le_div_of_nonneg_left hnum hcL hc
  unfold menuFactor
  rw [div_div_eq_mul_div]
  calc ((m : ℝ) - 1) * K / Real.log m *
        Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp (Real.log m / K)))
      ≤ ((m : ℝ) - 1) * K / cL * LU := mul_le_mul h1 hL hL0 (div_nonneg hnum hcL.le)
    _ ≤ γ := hfin

lemma lt_mf_of {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K) {cU aL LL γ : ℝ}
    (hc : Real.log m ≤ cU) (haL : aL ^ K ≤ (m : ℝ)) (haL1 : 1 ≤ aL)
    (hLL : LL ≤ -Real.log (1 - (aL - 1) / ((m : ℝ) - 1))) (hLL0 : 0 ≤ LL)
    (hfin : γ < ((m : ℝ) - 1) * K / cU * LL) :
    γ < menuFactor m K := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
  have hKne : K ≠ 0 := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hc0 : 0 < Real.log m := Real.log_pos hm1
  have hapow : Real.exp (Real.log m / K) ^ K = m := exp_div_pow hmpos hKne
  have ha0 : 0 < Real.exp (Real.log m / K) := Real.exp_pos _
  have hLa : aL ≤ Real.exp (Real.log m / K) := by
    rw [← pow_le_pow_iff_left₀ (by linarith) ha0.le hKne, hapow]; exact haL
  have ham : Real.exp (Real.log m / K) < m := by
    calc Real.exp (Real.log m / K) < Real.exp (Real.log m) :=
          Real.exp_lt_exp.2 (div_lt_self hc0 (by exact_mod_cast (show 1 < K by omega)))
      _ = m := Real.exp_log hmpos
  have hden : 0 < (m : ℝ) - aL := by linarith
  have hden' : 0 < (m : ℝ) - Real.exp (Real.log m / K) := by linarith
  have e : 1 - (aL - 1) / ((m : ℝ) - 1) = ((m : ℝ) - aL) / ((m : ℝ) - 1) := by
    rw [eq_div_iff hm1', sub_mul, div_mul_cancel₀ _ hm1']; ring
  rw [e, ← Real.log_inv, inv_div] at hLL
  have hL : LL ≤ Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp (Real.log m / K))) :=
    le_trans hLL (Real.log_le_log (div_pos (by linarith) hden)
      (div_le_div_of_nonneg_left (by linarith) hden' (by linarith)))
  have hnum : 0 ≤ ((m : ℝ) - 1) * K := mul_nonneg (by linarith) hKpos.le
  have hcU : 0 < cU := lt_of_lt_of_le hc0 hc
  have h1 : ((m : ℝ) - 1) * K / cU ≤ ((m : ℝ) - 1) * K / Real.log m :=
    div_le_div_of_nonneg_left hnum hc0 hc
  unfold menuFactor
  rw [div_div_eq_mul_div]
  calc γ < ((m : ℝ) - 1) * K / cU * LL := hfin
    _ ≤ ((m : ℝ) - 1) * K / Real.log m *
        Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp (Real.log m / K))) :=
      mul_le_mul h1 hL hLL0 (div_nonneg hnum hc0.le)

lemma mf_antitone {m : ℕ} (hm : 2 ≤ m) {K : ℕ} (hK : 2 ≤ K) :
    ∀ d : ℕ, menuFactor m (K + d) ≤ menuFactor m K := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have := (menu_factor_doubling_and_rate m hm).2.1 (K + d) (by omega)
    rw [← add_assoc]
    linarith
lemma nl_third : (0.4054649 : ℝ) ≤ -Real.log (1 - (1 / 3 : ℝ)) ∧
    -Real.log (1 - (1 / 3 : ℝ)) ≤ (0.4054653 : ℝ) :=
  ⟨le_trans (by norm_num [Finset.sum_range_succ]) (le_neglog (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 14),
   le_trans (neglog_le (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 14) (by norm_num [Finset.sum_range_succ])⟩
lemma nl_eighth : (0.1335313 : ℝ) ≤ -Real.log (1 - (1 / 8 : ℝ)) ∧
    -Real.log (1 - (1 / 8 : ℝ)) ≤ (0.1335314 : ℝ) :=
  ⟨le_trans (by norm_num [Finset.sum_range_succ]) (le_neglog (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) 14),
   le_trans (neglog_le (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) 14) (by norm_num [Finset.sum_range_succ])⟩
lemma nl_sixteenth : (0.0645385 : ℝ) ≤ -Real.log (1 - (1 / 16 : ℝ)) ∧
    -Real.log (1 - (1 / 16 : ℝ)) ≤ (0.0645386 : ℝ) :=
  ⟨le_trans (by norm_num [Finset.sum_range_succ]) (le_neglog (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 14),
   le_trans (neglog_le (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 14) (by norm_num [Finset.sum_range_succ])⟩
lemma nl_fifth : (0.2231435 : ℝ) ≤ -Real.log (1 - (1 / 5 : ℝ)) ∧
    -Real.log (1 - (1 / 5 : ℝ)) ≤ (0.2231436 : ℝ) :=
  ⟨le_trans (by norm_num [Finset.sum_range_succ]) (le_neglog (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 14),
   le_trans (neglog_le (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 14) (by norm_num [Finset.sum_range_succ])⟩
lemma log3_eq : Real.log (3 : ℝ) = Real.log 2 + -Real.log (1 - (1 / 3 : ℝ)) := by
  have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h1, Real.log_div]
  · ring
  all_goals norm_num
lemma log3_bounds : (1.0986120 : ℝ) ≤ Real.log (3 : ℝ) ∧ Real.log (3 : ℝ) ≤ (1.0986125 : ℝ) := by
  rw [log3_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have hthird := nl_third
  constructor <;> linarith [hthird.1, hthird.2]
lemma log7_eq : Real.log (7 : ℝ) = 3 * Real.log 2 - -Real.log (1 - (1 / 8 : ℝ)) := by
  have h1 : (1 : ℝ) - 1 / 8 = 7 / 2 ^ 3 := by norm_num
  rw [h1, Real.log_div, Real.log_pow]
  · push_cast; ring
  all_goals norm_num
lemma log7_bounds : (1.9459101 : ℝ) ≤ Real.log (7 : ℝ) ∧ Real.log (7 : ℝ) ≤ (1.9459103 : ℝ) := by
  rw [log7_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have heighth := nl_eighth
  constructor <;> linarith [heighth.1, heighth.2]
lemma log14_eq : Real.log (14 : ℝ) = 4 * Real.log 2 - -Real.log (1 - (1 / 8 : ℝ)) := by
  have h1 : (1 : ℝ) - 1 / 8 = 14 / 2 ^ 4 := by norm_num
  rw [h1, Real.log_div, Real.log_pow]
  · push_cast; ring
  all_goals norm_num
lemma log14_bounds : (2.6390573 : ℝ) ≤ Real.log (14 : ℝ) ∧ Real.log (14 : ℝ) ≤ (2.6390575 : ℝ) := by
  rw [log14_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have heighth := nl_eighth
  constructor <;> linarith [heighth.1, heighth.2]
lemma log30_eq : Real.log (30 : ℝ) = 5 * Real.log 2 - -Real.log (1 - (1 / 16 : ℝ)) := by
  have h1 : (1 : ℝ) - 1 / 16 = 30 / 2 ^ 5 := by norm_num
  rw [h1, Real.log_div, Real.log_pow]
  · push_cast; ring
  all_goals norm_num
lemma log30_bounds : (3.4011973 : ℝ) ≤ Real.log (30 : ℝ) ∧ Real.log (30 : ℝ) ≤ (3.4011975 : ℝ) := by
  rw [log30_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have hsixteenth := nl_sixteenth
  constructor <;> linarith [hsixteenth.1, hsixteenth.2]
lemma log90_eq : Real.log (90 : ℝ) = 5 * Real.log 2 + 2 * -Real.log (1 - (1 / 3 : ℝ)) + -Real.log (1 - (1 / 5 : ℝ)) := by
  have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have h2 : (1 : ℝ) - 1 / 5 = 2 ^ 2 / 5 := by norm_num
  have h3 : (90 : ℝ) = 2 * 3 ^ 2 * 5 := by norm_num
  rw [h1, h2, h3, Real.log_div, Real.log_div, Real.log_mul, Real.log_mul, Real.log_pow, Real.log_pow]
  · push_cast; ring
  all_goals norm_num
lemma log90_bounds : (4.4998092 : ℝ) ≤ Real.log (90 : ℝ) ∧ Real.log (90 : ℝ) ≤ (4.4998102 : ℝ) := by
  rw [log90_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have hthird := nl_third
  have hfifth := nl_fifth
  constructor <;> linarith [hthird.1, hthird.2, hfifth.1, hfifth.2]
lemma up_ft_3_4 : menuFactor 3 4 ≤ (4 / 3 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((13161 / 10000 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((13161 / 10000 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 3) (K := 4) (cL := 1.0986120) (aU := (13161 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log3_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_ft_3_3 : (4 / 3 : ℝ) < menuFactor 3 3 := by
  have hx0 : (0 : ℝ) ≤ ((7211 / 5000 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((7211 / 5000 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 3) (K := 3) (cU := 1.0986125) (aL := (7211 / 5000 : ℝ)) (by norm_num) (by norm_num)
    (log3_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_ft_7_5 : menuFactor 7 5 ≤ (4 / 3 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((7379 / 5000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((7379 / 5000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 7) (K := 5) (cL := 1.9459101) (aU := (7379 / 5000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log7_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_ft_7_4 : (4 / 3 : ℝ) < menuFactor 7 4 := by
  have hx0 : (0 : ℝ) ≤ ((3253 / 2000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((3253 / 2000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 7) (K := 4) (cU := 1.9459103) (aL := (3253 / 2000 : ℝ)) (by norm_num) (by norm_num)
    (log7_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_ft_14_6 : menuFactor 14 6 ≤ (4 / 3 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((621 / 400 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((621 / 400 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 14) (K := 6) (cL := 2.6390573) (aU := (621 / 400 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log14_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_ft_14_5 : (4 / 3 : ℝ) < menuFactor 14 5 := by
  have hx0 : (0 : ℝ) ≤ ((2119 / 1250 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((2119 / 1250 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 14) (K := 5) (cU := 2.6390575) (aL := (2119 / 1250 : ℝ)) (by norm_num) (by norm_num)
    (log14_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_ft_30_7 : menuFactor 30 7 ≤ (4 / 3 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((16257 / 10000 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((16257 / 10000 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 30) (K := 7) (cL := 3.4011973) (aU := (16257 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log30_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_ft_30_6 : (4 / 3 : ℝ) < menuFactor 30 6 := by
  have hx0 : (0 : ℝ) ≤ ((17627 / 10000 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((17627 / 10000 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 30) (K := 6) (cU := 3.4011975) (aL := (17627 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (log30_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_ft_90_9 : menuFactor 90 9 ≤ (4 / 3 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((16487 / 10000 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((16487 / 10000 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 90) (K := 9) (cL := 4.4998092) (aU := (16487 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log90_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_ft_90_8 : (4 / 3 : ℝ) < menuFactor 90 8 := by
  have hx0 : (0 : ℝ) ≤ ((351 / 200 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((351 / 200 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 90) (K := 8) (cU := 4.4998102) (aL := (351 / 200 : ℝ)) (by norm_num) (by norm_num)
    (log90_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_sf_3_5 : menuFactor 3 5 ≤ (6 / 5 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((6229 / 5000 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((6229 / 5000 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 3) (K := 5) (cL := 1.0986120) (aU := (6229 / 5000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log3_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_sf_3_4 : (6 / 5 : ℝ) < menuFactor 3 4 := by
  have hx0 : (0 : ℝ) ≤ ((329 / 250 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((329 / 250 : ℝ) - 1) / ((3 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 3) (K := 4) (cU := 1.0986125) (aL := (329 / 250 : ℝ)) (by norm_num) (by norm_num)
    (log3_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_sf_7_7 : menuFactor 7 7 ≤ (6 / 5 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((2641 / 2000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((2641 / 2000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 7) (K := 7) (cL := 1.9459101) (aU := (2641 / 2000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log7_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_sf_7_6 : (6 / 5 : ℝ) < menuFactor 7 6 := by
  have hx0 : (0 : ℝ) ≤ ((1383 / 1000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((1383 / 1000 : ℝ) - 1) / ((7 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 7) (K := 6) (cU := 1.9459103) (aL := (1383 / 1000 : ℝ)) (by norm_num) (by norm_num)
    (log7_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_sf_14_9 : menuFactor 14 9 ≤ (6 / 5 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((838 / 625 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((838 / 625 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 14) (K := 9) (cL := 2.6390573) (aU := (838 / 625 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log14_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_sf_14_8 : (6 / 5 : ℝ) < menuFactor 14 8 := by
  have hx0 : (0 : ℝ) ≤ ((3477 / 2500 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((3477 / 2500 : ℝ) - 1) / ((14 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 14) (K := 8) (cU := 2.6390575) (aL := (3477 / 2500 : ℝ)) (by norm_num) (by norm_num)
    (log14_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_sf_30_10 : menuFactor 30 10 ≤ (6 / 5 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((3513 / 2500 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((3513 / 2500 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 30) (K := 10) (cL := 3.4011973) (aU := (3513 / 2500 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log30_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_sf_30_9 : (6 / 5 : ℝ) < menuFactor 30 9 := by
  have hx0 : (0 : ℝ) ≤ ((912 / 625 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((912 / 625 : ℝ) - 1) / ((30 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 30) (K := 9) (cU := 3.4011975) (aL := (912 / 625 : ℝ)) (by norm_num) (by norm_num)
    (log30_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
lemma up_sf_90_13 : menuFactor 90 13 ≤ (6 / 5 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((1767 / 1250 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((1767 / 1250 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact mf_le_of (m := 90) (K := 13) (cL := 4.4998092) (aU := (1767 / 1250 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (log90_bounds).1 (by norm_num) (by norm_num) (by norm_num) (neglog_le hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ])

lemma lo_sf_90_12 : (6 / 5 : ℝ) < menuFactor 90 12 := by
  have hx0 : (0 : ℝ) ≤ ((14549 / 10000 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) := by norm_num
  have hx1 : ((14549 / 10000 : ℝ) - 1) / ((90 : ℕ) - 1 : ℝ) < 1 := by norm_num
  exact lt_mf_of (m := 90) (K := 12) (cU := 4.4998102) (aL := (14549 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (log90_bounds).2 (by norm_num) (by norm_num) (le_neglog hx0 hx1 6)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
end LevelsTableAux

open LevelsTableAux in
theorem solution :
    (∀ mK ∈ ([(3, 4), (7, 5), (14, 6), (30, 7), (90, 9)] : List (ℕ × ℕ)),
        menuFactor mK.1 mK.2 ≤ 4 / 3 ∧
          ∀ K : ℕ, 2 ≤ K → K < mK.2 → 4 / 3 < menuFactor mK.1 K) ∧
      ∀ mK ∈ ([(3, 5), (7, 7), (14, 9), (30, 10), (90, 13)] : List (ℕ × ℕ)),
        menuFactor mK.1 mK.2 ≤ 6 / 5 ∧
          ∀ K : ℕ, 2 ≤ K → K < mK.2 → 6 / 5 < menuFactor mK.1 K := by
  have below : ∀ {m Kstar : ℕ} {γ : ℝ}, 2 ≤ m → 3 ≤ Kstar → γ < menuFactor m (Kstar - 1) →
      ∀ K : ℕ, 2 ≤ K → K < Kstar → γ < menuFactor m K := by
    intro m Kstar γ hm hK hγ K hK2 hKlt
    have := mf_antitone hm hK2 (Kstar - 1 - K)
    rw [show K + (Kstar - 1 - K) = Kstar - 1 by omega] at this
    linarith
  refine ⟨fun mK hmK => ?_, fun mK hmK => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmK
    rcases hmK with rfl | rfl | rfl | rfl | rfl
    · exact ⟨up_ft_3_4, below (m := 3) (Kstar := 4) (by norm_num) (by norm_num) lo_ft_3_3⟩
    · exact ⟨up_ft_7_5, below (m := 7) (Kstar := 5) (by norm_num) (by norm_num) lo_ft_7_4⟩
    · exact ⟨up_ft_14_6, below (m := 14) (Kstar := 6) (by norm_num) (by norm_num) lo_ft_14_5⟩
    · exact ⟨up_ft_30_7, below (m := 30) (Kstar := 7) (by norm_num) (by norm_num) lo_ft_30_6⟩
    · exact ⟨up_ft_90_9, below (m := 90) (Kstar := 9) (by norm_num) (by norm_num) lo_ft_90_8⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmK
    rcases hmK with rfl | rfl | rfl | rfl | rfl
    · exact ⟨up_sf_3_5, below (m := 3) (Kstar := 5) (by norm_num) (by norm_num) lo_sf_3_4⟩
    · exact ⟨up_sf_7_7, below (m := 7) (Kstar := 7) (by norm_num) (by norm_num) lo_sf_7_6⟩
    · exact ⟨up_sf_14_9, below (m := 14) (Kstar := 9) (by norm_num) (by norm_num) lo_sf_14_8⟩
    · exact ⟨up_sf_30_10, below (m := 30) (Kstar := 10) (by norm_num) (by norm_num) lo_sf_30_9⟩
    · exact ⟨up_sf_90_13, below (m := 90) (Kstar := 13) (by norm_num) (by norm_num) lo_sf_90_12⟩
