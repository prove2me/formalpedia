-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_bridge_core_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T04:17:46.163758+00:00
-- url     : https://prove2.me/submissions/99220a42-fa3c-4f6e-90d6-fdb0e6b37175
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_76.hex_be.Thm_Helfgott_etaTwo_first_case_core_book_v2

open Real
namespace Helfgott

noncomputable def delta0 (δ : ℝ) : ℝ := max 2 (|δ| / 4)

lemma T3_rpow {T : ℝ} (hT : 0 < T) :
    (T ^ 3) ^ (1 / 3 : ℝ) = T ∧ (T ^ 3) ^ (2 / 3 : ℝ) = T ^ 2 ∧
      (T ^ 3) ^ (5 / 6 : ℝ) = T ^ 2 * √T := by
  have h3 : (T ^ 3) ^ (1 / 3 : ℝ) = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  refine ⟨h3, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  · have h23 : (T ^ 3) ^ (2 / 3 : ℝ) = T ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
    have h16 : (T ^ 3) ^ (1 / 6 : ℝ) = √T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow]; norm_num
    rw [show (5 / 6 : ℝ) = 2 / 3 + 1 / 6 by norm_num,
      Real.rpow_add (by positivity : (0 : ℝ) < T ^ 3), h23, h16]

lemma exp_six_tenths_le : rexp 0.6 ≤ 1.8223 := by
  have h := Real.exp_bound' (x := 0.6) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_fifteen_six_le : rexp 15.6 ≤ 6e6 := by
  have h1 : rexp 15.6 = rexp 1 ^ 15 * rexp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have h15 : rexp 1 ^ 15 ≤ 2.7182818286 ^ 15 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 15
  rw [h1]
  calc rexp 1 ^ 15 * rexp 0.6 ≤ 2.7182818286 ^ 15 * 1.8223 :=
        mul_le_mul h15 exp_six_tenths_le (Real.exp_pos _).le (by positivity)
    _ ≤ 6e6 := by norm_num

lemma fifteen_six_le_log {T : ℝ} (hT : 6e6 ≤ T) : 15.6 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_fifteen_six_le.trans hT

lemma log_fifteen_six_le : Real.log 15.6 ≤ 2.75 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : rexp 2.75 = rexp 1 ^ 2 * rexp 0.75 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have h2 : (2.7182818283 : ℝ) ^ 2 ≤ rexp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
  have h3 := Real.sum_le_exp_of_nonneg (x := 0.75) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  rw [h1]
  nlinarith [Real.exp_pos 0.75]

lemma exp_half_ge {s s₀ : ℝ} (h : s₀ ≤ s) :
    rexp (s₀ / 2) * (1 + (s - s₀) / 2 + (s - s₀) ^ 2 / 8) ≤ rexp (s / 2) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := (s - s₀) / 2) (by linarith)
  have e : rexp (s / 2) = rexp (s₀ / 2) * rexp ((s - s₀) / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) h1) (Real.exp_pos _).le

lemma sqrt_ge_of_log {L : ℝ} (hL : 15.6 ≤ L) :
    √15.6 * (1 + (Real.log L - Real.log 15.6) / 2 + (Real.log L - Real.log 15.6) ^ 2 / 8) ≤ √L := by
  have hL0 : 0 < L := by linarith
  have h := exp_half_ge (Real.log_le_log (by norm_num) hL)
  have e1 : ∀ z : ℝ, 0 < z → rexp (Real.log z / 2) = √z := fun z hz => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]; ring_nf
  rwa [e1 _ hL0, e1 _ (by norm_num)] at h

lemma sqrt_fifteen_six_ge : (3.9496 : ℝ) ≤ √15.6 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

lemma bridge_numeric_main {L : ℝ} (hL : 15.6 ≤ L) :
    ((0.27125 * (Real.log L - 1.06) + 0.41415) * L + 0.8764) *
        √(3.0001 * (1.948 * Real.log L + 1)) + (4.38 + 2.5 + 3.8) ≤ 1.434 * (L * √L) := by
  have hsq := sqrt_ge_of_log hL
  have h39 := sqrt_fifteen_six_ge
  have hl15 := log_fifteen_six_le
  have hmono : Real.log 15.6 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  set s := Real.log L
  set d := s - Real.log 15.6
  have hd : 0 ≤ d := sub_nonneg.2 hmono
  have hs : s ≤ 2.75 + d := by simp only [d]; linarith
  have hs0 : 2.7 ≤ s := by
    have : Real.log 15.6 ≥ 2.7 := by
      rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num)]
      have e : rexp 2.7 = rexp 1 ^ 2 * rexp 0.7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h := Real.exp_bound' (x := 0.7) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      have he := Real.exp_one_lt_d9
      have h12 : rexp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
      rw [e]; nlinarith [Real.exp_pos 0.7]
    linarith
  set B := 3.0001 * (1.948 * s + 1)
  have hB : 0 ≤ B := by positivity
  have hsB : √B ≤ B * (100 / 874) + 2.185 := by
    have h : 8.74 * √B ≤ B + 19.0969 := by nlinarith [Real.sq_sqrt hB, sq_nonneg (√B - 4.37)]
    linarith
  set A := 0.27125 * (s - 1.06) + 0.41415 + 0.0562
  have hA : 0 ≤ 0.27125 * (s - 1.06) + 0.41415 := by nlinarith
  have hN : ((0.27125 * (s - 1.06) + 0.41415) * L + 0.8764) * √B ≤
      L * (A * (B * (100 / 874) + 2.185)) := by
    have h1 : 0.8764 ≤ 0.0562 * L := by linarith
    have h2 : 0 ≤ √B := Real.sqrt_nonneg _
    have hA' : 0 ≤ A := by simp only [A]; linarith
    calc ((0.27125 * (s - 1.06) + 0.41415) * L + 0.8764) * √B
        ≤ ((0.27125 * (s - 1.06) + 0.41415) * L + 0.0562 * L) * √B := by gcongr
      _ = L * (A * √B) := by simp only [A]; ring
      _ ≤ _ := by gcongr
  have hc : 4.38 + 2.5 + 3.8 ≤ L * 0.69 := by linarith
  have hmon : A * (B * (100 / 874) + 2.185) ≤ (0.27125 * (2.75 + d - 1.06) + 0.41415 + 0.0562) *
      (3.0001 * (1.948 * (2.75 + d) + 1) * (100 / 874) + 2.185) := by
    have h1 : A ≤ 0.27125 * (2.75 + d - 1.06) + 0.41415 + 0.0562 := by simp only [A]; linarith
    have h2 : B * (100 / 874) + 2.185 ≤ 3.0001 * (1.948 * (2.75 + d) + 1) * (100 / 874) + 2.185 := by
      simp only [B]; nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have hpoly : (0.27125 * (2.75 + d - 1.06) + 0.41415 + 0.0562) *
      (3.0001 * (1.948 * (2.75 + d) + 1) * (100 / 874) + 2.185) + 0.69 ≤
      1.434 * (3.9496 * (1 + d / 2 + d ^ 2 / 8)) := by
    nlinarith [mul_nonneg hd hd]
  have hR : 1.434 * (3.9496 * (1 + d / 2 + d ^ 2 / 8)) ≤ 1.434 * √L := by
    have : 3.9496 * (1 + d / 2 + d ^ 2 / 8) ≤ √15.6 * (1 + d / 2 + d ^ 2 / 8) :=
      mul_le_mul_of_nonneg_right h39 (by positivity)
    linarith
  have hL0 : 0 ≤ L := by linarith
  have key : A * (B * (100 / 874) + 2.185) + 0.69 ≤ 1.434 * √L := by linarith
  nlinarith [mul_le_mul_of_nonneg_left key hL0]

lemma bridge_numeric_third {T : ℝ} (hT : 6e6 ≤ T) :
    6.0002 * ((1.948 * Real.log (Real.log T) + 1) * (13 / 4 * Real.log T + 7.82) +
      13.66 * Real.log T + 37.55) ≤ 2.5 * √T := by
  have hT0 : 0 < T := by linarith
  have hsT : √T = rexp (Real.log T / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT0]; ring_nf
  set L := Real.log T
  have hL := fifteen_six_le_log hT
  have hlog : Real.log L ≤ 0.3679 * L := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L / rexp 1 by positivity)
    rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h
    have he := Real.exp_one_gt_d9
    have : L / rexp 1 ≤ 0.3679 * L := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have h78 : (2400 : ℝ) ≤ rexp 7.8 := by
    have e : rexp 7.8 = rexp 1 ^ 7 * rexp 0.8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h := Real.sum_le_exp_of_nonneg (x := 0.8) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have he := Real.exp_one_gt_d9
    have h7 : (2.7182818283 : ℝ) ^ 7 ≤ rexp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    rw [e]; nlinarith [Real.exp_pos 0.8]
  have hgrow := exp_half_ge (s := L) (s₀ := 15.6) hL
  have e2 : rexp (15.6 / 2) = rexp 7.8 := by norm_num
  rw [e2] at hgrow
  set d := L - 15.6
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hLd : L = 15.6 + d := by simp only [d]; ring
  have hY : (1.948 * Real.log L + 1) * (13 / 4 * L + 7.82) ≤ (1.948 * (0.3679 * L) + 1) *
      (13 / 4 * L + 7.82) := by
    have : 0 ≤ 13 / 4 * L + 7.82 := by linarith
    nlinarith
  rw [hsT]
  have hq : 0 ≤ 1 + d / 2 + d ^ 2 / 8 := by positivity
  have hexp : 2400 * (1 + d / 2 + d ^ 2 / 8) ≤ rexp (L / 2) :=
    (mul_le_mul_of_nonneg_right h78 hq).trans hgrow
  have hP : 6.0002 * ((1.948 * (0.3679 * L) + 1) * (13 / 4 * L + 7.82) + 13.66 * L + 37.55) ≤
      2.5 * (2400 * (1 + d / 2 + d ^ 2 / 8)) := by
    rw [hLd]; nlinarith [mul_nonneg hd hd]
  linarith

lemma two_le_logL {T t : ℝ} (ht : 0 < t) (htT : t ≤ T / 3) :
    2 ≤ Real.log (9 * T / (2.004 * t)) := by
  have hT : 0 < T := by linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  have : rexp 2 ≤ 7.39 := by
    calc rexp 2 = rexp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2
      _ ≤ 7.39 := by norm_num
  refine this.trans ?_
  rw [le_div_iff₀ (by positivity)]; nlinarith

lemma Rbook_le_loglog {T t : ℝ} (hT : 6e6 ≤ T) (ht2 : 2 ≤ t) (htT : t ≤ T / 3) :
    Rbook (T ^ 3) t ≤ 0.27125 * (Real.log (Real.log T) - 1.06) + 0.41415 := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hL := fifteen_six_le_log hT
  have h2 := two_le_logL ht0 htT
  have h4 : Real.log (4 * t) ≤ Real.log T + 0.29 := by
    have : Real.log (4 * t) ≤ Real.log (4 / 3 * T) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at this
    have h43 : Real.log (4 / 3) ≤ 0.29 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h := Real.sum_le_exp_of_nonneg (x := 0.29) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    linarith
  have h4' : 0 ≤ Real.log (4 * t) := Real.log_nonneg (by linarith)
  have hin : 1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) ≤ Real.log T / (29 / 10) := by
    have : Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) ≤ Real.log (4 * t) / 4 :=
      div_le_div_of_nonneg_left h4' (by norm_num) (by linarith)
    linarith
  have hpos : 0 < 1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) := by positivity
  have h1' : (T ^ 3) ^ (1 / 3 : ℝ) = T := (T3_rpow hT0).1
  rw [Rbook, h1']
  have hle : Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t)))) ≤
      Real.log (Real.log T) - 1.06 := by
    refine (Real.log_le_log hpos hin).trans ?_
    have e : Real.log (Real.log T / (29 / 10)) = Real.log (Real.log T) - Real.log (29 / 10) :=
      Real.log_div (by linarith) (by norm_num)
    rw [e]
    have h106 : 1.06 ≤ Real.log (29 / 10) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_bound' (x := 0.06) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      have e2 : rexp 1.06 = rexp 1 * rexp 0.06 := by rw [← Real.exp_add]; norm_num
      have hh := Real.exp_one_lt_d9
      rw [e2]; nlinarith [Real.exp_pos 0.06, Real.exp_pos 1]
    linarith
  linarith

end Helfgott

open Helfgott

set_option maxHeartbeats 4000000 in
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hratio : (q : ℝ) / (Nat.totient q : ℝ) ≤ 1.948 * Real.log (Real.log (z ^ (1 / 3 : ℝ))) + 1)
    (hlow : 2 * (z ^ (1 / 3 : ℝ) / 6) *
        (1 - (z ^ (1 / 3 : ℝ) / 6) / (3 / 4 * z ^ (2 / 3 : ℝ))) ≤ |δ| * (q : ℝ) / 4) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      1.434 * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) *
        (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) := by
  have hz0 : 0 < z := by linarith
  set T := z ^ (1 / 3 : ℝ) with hTdef
  have hT0 : 0 < T := by rw [hTdef]; exact Real.rpow_pos_of_pos hz0 _
  have hzT : T ^ 3 = z := by
    rw [hTdef]
    have h := Real.rpow_inv_natCast_pow (x := z) hz0.le (n := 3) (by norm_num)
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact h
  have hT6 : (6e6 : ℝ) ≤ T := by
    by_contra hcon
    push_neg at hcon
    have h6 : ((6e6 : ℝ) ^ 3) = 2.16e20 := by norm_num
    have hcube : T ^ 3 < (6e6 : ℝ) ^ 3 := pow_lt_pow_left₀ hcon hT0.le (by norm_num)
    rw [hzT, h6] at hcube
    linarith
  obtain ⟨r1, r2, r3⟩ := T3_rpow hT0
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hφ0 : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq1
  have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have hδT : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)) := by
    have h := hδ
    rw [← hzT, r2] at h
    exact h
  have hδq : |δ| * (q : ℝ) ≤ 4 * T / 3 := by
    have hpos3 : (0 : ℝ) < T ^ 3 := pow_pos hT0 3
    have h1 : |δ| / T ^ 3 ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)) := by
      have h := hδT
      rw [abs_div, abs_of_pos hpos3] at h
      exact h
    have h2 : |δ| * ((q : ℝ) * (3 / 4 * T ^ 2)) ≤ 1 * T ^ 3 := by
      rw [div_le_div_iff₀ hpos3 (by positivity)] at h1
      exact h1
    rw [one_mul] at h2
    have h3 : |δ| * (q : ℝ) * (3 / 4 * T ^ 2) ≤ 4 * T / 3 * (3 / 4 * T ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hlowT : 2 * (T / 6) * (1 - (T / 6) / (3 / 4 * T ^ 2)) ≤ |δ| * (q : ℝ) / 4 := by
    rw [hz23] at hlow
    exact hlow
  set t := max 2 (|δ| / 4) * (q : ℝ) with ht
  set tf := max 2 (|δ| / 4) * (Nat.totient q : ℝ) with htf
  have ht2 : 2 ≤ t := by
    rw [ht]
    nlinarith [le_max_left 2 (|δ| / 4)]
  have htT : t ≤ T / 3 := by
    rw [ht]
    rcases le_total 2 (|δ| / 4) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; nlinarith [hqT]
  have ht0 : 0 < t := by linarith
  set L := Real.log T with hLdef
  have hL : 15.6 ≤ L := by
    rw [hLdef]; exact fifteen_six_le_log hT6
  have hF : (q : ℝ) / (Nat.totient q : ℝ) ≤ 1.948 * Real.log L + 1 := hratio
  have hFb0 : 0 < 1.948 * Real.log L + 1 := by
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    linarith
  have htlow : T / 3.0001 ≤ t := by
    have h1 : |δ| * (q : ℝ) / 4 ≤ t := by
      rw [ht]
      have := le_max_right 2 (|δ| / 4)
      nlinarith
    have h2 : T / 3.0001 ≤ 2 * (T / 6) * (1 - (T / 6) / (3 / 4 * T ^ 2)) := by
      have e : 2 * (T / 6) * (1 - (T / 6) / (3 / 4 * T ^ 2)) = T / 3 - 2 / 27 := by
        field_simp; ring
      rw [e]
      have hq2 : T / 3 - T / 3.0001 = T / 90003 := by ring
      have h27 : (2 : ℝ) / 27 ≤ T / 90003 := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 27) (by norm_num : (0 : ℝ) < 90003)]
        nlinarith
      linarith
    linarith
  have hT3t : T ≤ 3.0001 * t := by
    rw [div_le_iff₀ (by norm_num)] at htlow; linarith
  have hlt : Real.log t ≤ L := by
    have h' : Real.log t ≤ Real.log T := Real.log_le_log ht0 (by linarith [htT])
    rw [hLdef]; exact h'
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hden2 : 0 < 2 * Real.log (9 * T / (2.004 * t)) := by
    have h2 := two_le_logL (T := T) (t := t) ht0 htT
    linarith
  have h4'' : 0 ≤ Real.log (4 * t) := Real.log_nonneg (by linarith)
  have hRbook0 : 0 ≤ Rbook (T ^ 3) t := by
    rw [Rbook, r1]
    have hF0 : 0 ≤ Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) := div_nonneg h4'' hden2.le
    have hlog1 : 0 ≤ Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t)))) :=
      Real.log_nonneg (by linarith)
    linarith
  have hRb0 : 0 ≤ 0.27125 * (Real.log L - 1.06) + 0.41415 := by
    have hl : 2.7 ≤ Real.log L := by
      have h1 : (2.7 : ℝ) ≤ Real.log 15.6 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have e : rexp 2.7 = rexp 1 ^ 2 * rexp 0.7 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        have h := Real.exp_bound' (x := 0.7) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        have he := Real.exp_one_lt_d9
        have h12 : rexp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
        rw [e]; nlinarith [Real.exp_pos 0.7]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 15.6) hL]
    linarith
  have hRbook : Rbook (T ^ 3) t ≤ 0.27125 * (Real.log L - 1.06) + 0.41415 := by
    have h' := Rbook_le_loglog hT6 ht2 htT
    rw [← hLdef] at h'
    exact h'
  have hden : T / (3.0001 * (1.948 * Real.log L + 1)) ≤
      max 2 (|δ| / 4) * (Nat.totient q : ℝ) := by
    rw [← htf]
    have hqφ : (q : ℝ) ≤ (1.948 * Real.log L + 1) * (Nat.totient q : ℝ) := by
      rw [div_le_iff₀ hφ0] at hF
      exact hF
    have hmax0 : 0 ≤ max 2 (|δ| / 4) := le_trans (by norm_num) (le_max_left 2 (|δ| / 4))
    have hle1 : t ≤ max 2 (|δ| / 4) * ((1.948 * Real.log L + 1) * (Nat.totient q : ℝ)) := by
      rw [ht]
      exact mul_le_mul_of_nonneg_left hqφ hmax0
    rw [div_le_iff₀ (by positivity)]
    nlinarith [htlow, hle1]
  have hT3 : T ^ 3 = T ^ 2 * √T * √T := by rw [mul_assoc, Real.mul_self_sqrt hT0.le]; ring
  have hqT2 : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 := by
    rw [← hTdef]; exact hqT
  have key := etaTwo_first_case_core_book_v2 z δ a q α hz happrox hq1 hcop hqQ hδ hqT2
  rw [← hzT, r3] at key
  rw [← ht, ← htf] at key
  set N := Rbook (T ^ 3) t * Real.log t + 0.8764 with hN
  have hN0 : 0 ≤ N := by
    rw [hN]
    nlinarith [hRbook0, hlogt]
  have hNle : N ≤ (0.27125 * (Real.log L - 1.06) + 0.41415) * L + 0.8764 := by
    have h1 : Rbook (T ^ 3) t * Real.log t ≤ (0.27125 * (Real.log L - 1.06) + 0.41415) * Real.log t :=
      mul_le_mul_of_nonneg_right hRbook hlogt
    have h2 : (0.27125 * (Real.log L - 1.06) + 0.41415) * Real.log t ≤
        (0.27125 * (Real.log L - 1.06) + 0.41415) * L :=
      mul_le_mul_of_nonneg_left hlt hRb0
    rw [hN]
    linarith
  have t1 : N / √tf * T ^ 3 ≤ N * √(3.0001 * (1.948 * Real.log L + 1)) * (T ^ 2 * √T) := by
    have h1 : √(T / (3.0001 * (1.948 * Real.log L + 1))) ≤ √tf := Real.sqrt_le_sqrt hden
    have h2 : √(T / (3.0001 * (1.948 * Real.log L + 1))) =
        √T / √(3.0001 * (1.948 * Real.log L + 1)) := Real.sqrt_div' _ (by positivity)
    have hp : 0 < √(3.0001 * (1.948 * Real.log L + 1)) := Real.sqrt_pos.2 (by positivity)
    rw [h2] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
    calc N * T ^ 3 = N * √(3.0001 * (1.948 * Real.log L + 1)) * (T ^ 2 * √T) *
          (√T / √(3.0001 * (1.948 * Real.log L + 1))) := by
          rw [hT3]; field_simp
      _ ≤ _ := by gcongr
  have t2 : 2.511 * T ^ 3 / √t ≤ 4.38 * (T ^ 2 * √T) := by
    have h1 : √(T / 3.0001) ≤ √t := Real.sqrt_le_sqrt htlow
    have h2 : √(T / 3.0001) = √T / √3.0001 := Real.sqrt_div' _ (by norm_num)
    have h3 : √3.0001 ≤ 1.73209 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h2] at h1
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
    calc 2.511 * T ^ 3 = 2.511 * √3.0001 * (T ^ 2 * √T) * (√T / √3.0001) := by
          rw [hT3]; field_simp
      _ ≤ 4.38 * (T ^ 2 * √T) * (√T / √3.0001) := by gcongr; nlinarith
      _ ≤ _ := by gcongr
  have t3 : 2 * T ^ 3 / t * ((q : ℝ) / (Nat.totient q : ℝ) *
        (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55) ≤ 2.5 * (T ^ 2 * √T) := by
    have h1 : 2 * T ^ 3 / t ≤ 6.0002 * T ^ 2 := by
      rw [div_le_iff₀ ht0]
      nlinarith [sq_nonneg T]
    have h2 : (q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t +
        37.55 ≤ (1.948 * Real.log L + 1) * (13 / 4 * L + 7.82) + 13.66 * L + 37.55 := by
      have hq' : (q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log t + 7.82) ≤
          (1.948 * Real.log L + 1) * (13 / 4 * L + 7.82) :=
        mul_le_mul hF (by linarith) (by positivity) hFb0.le
      linarith
    have h3 : 6.0002 * ((1.948 * Real.log L + 1) * (13 / 4 * L + 7.82) + 13.66 * L + 37.55) ≤
        2.5 * √T := by
      have h := bridge_numeric_third hT6
      rw [← hLdef] at h
      exact h
    have hpos : 0 ≤ (q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log t + 7.82) +
        13.66 * Real.log t + 37.55 := by positivity
    calc 2 * T ^ 3 / t * ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log t + 7.82) +
          13.66 * Real.log t + 37.55)
        ≤ 6.0002 * T ^ 2 * ((1.948 * Real.log L + 1) * (13 / 4 * L + 7.82) + 13.66 * L + 37.55) :=
          mul_le_mul h1 h2 hpos (by positivity)
      _ = T ^ 2 * (6.0002 * ((1.948 * Real.log L + 1) * (13 / 4 * L + 7.82) + 13.66 * L + 37.55)) := by
          ring
      _ ≤ T ^ 2 * (2.5 * √T) := by gcongr
      _ = _ := by ring
  have hmain := bridge_numeric_main hL
  have hfin : N * √(3.0001 * (1.948 * Real.log L + 1)) ≤ 1.434 * (L * √L) - (4.38 + 2.5 + 3.8) := by
    have h1 : N * √(3.0001 * (1.948 * Real.log L + 1)) ≤
        ((0.27125 * (Real.log L - 1.06) + 0.41415) * L + 0.8764) *
          √(3.0001 * (1.948 * Real.log L + 1)) := mul_le_mul_of_nonneg_right hNle (Real.sqrt_nonneg _)
    linarith
  have hP : 0 < T ^ 2 * √T := by positivity
  rw [← hzT]
  refine key.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hfin hP.le]
