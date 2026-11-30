-- Prove2me | solution 1 for RGGThreshold.rbg_ab
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:07.427687+00:00
-- url     : https://prove2.me/submissions/29968151-ab02-4dc4-91a9-dd39f82fb6b5

import Mathlib

namespace RBG

lemma le_sqrt_of_sq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at this

set_option maxHeartbeats 800000 in
lemma Ab_le (Q K p n L d r E1 : ℝ) (hQ1 : 1 ≤ Q) (hK : 0 ≤ K) (hp0 : 0 < p) (hn1 : 1 ≤ n)
    (hL1 : 1 ≤ L) (hd0 : 0 < d) (hr : r = 10 * Real.sqrt (n * L) / Real.sqrt d)
    (hrr : 2 * Q * r ≤ 1) (hE1 : Real.sqrt d * E1 * n ≤ 1 / 6) (hE10 : 0 ≤ E1)
    (hg : 24 * (300 * Q ^ 4 * (K + 2) * r) * Real.sqrt n ≤ 1)
    (F2 : (180 * Q * p * n) ^ 2 ≤ d) (hpsn : 1 ≤ p * Real.sqrt n) :
    3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * L)) +
      Real.sqrt d / 2 * (2 * Q * (r / Real.sqrt d) * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1 * (2 * Q * (K * p * n)) +
        300 * Q ^ 4 * (K + 2) * r *
          (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * (r / Real.sqrt d)) + n * E1)) ≤
      2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * L)) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  set s := Real.sqrt d with hsdef
  set a := Real.sqrt (n * L) with ha
  set sn := Real.sqrt n with hsn
  set γ := 300 * Q ^ 4 * (K + 2) * r with hγ
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hsn1 : 1 ≤ sn := by rw [hsn, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn1
  have hasn : sn ≤ a := by
    rw [hsn, ha]; exact Real.sqrt_le_sqrt (by nlinarith)
  have ha1 : 1 ≤ a := le_trans hsn1 hasn
  have hnsn : n = sn ^ 2 := by rw [hsn, Real.sq_sqrt (by linarith)]
  have e : s / 2 * (2 * Q * (r / s) * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1 * (2 * Q * (K * p * n)) +
        γ * (2 * Q * (K * p * n) * (1 / s + 2 * Q * (r / s)) + n * E1)) =
      1 / 2 * (6 * Q ^ 3 * K * p * (p * n * r) + 2 * Q * K * p * (s * E1 * n) +
        γ * (2 * Q * K * p * n * (1 + 2 * Q * r) + s * E1 * n)) := by
    field_simp; ring
  rw [e]
  have hP : 0 ≤ p * a := by positivity
  have hQK : Q * K ≤ Q ^ 2 * (K + 2) := by
    have hQQ : Q ≤ Q ^ 2 := by nlinarith
    have a1 : Q * K ≤ Q ^ 2 * K := mul_le_mul_of_nonneg_right hQQ hK
    have a2 : Q ^ 2 * K ≤ Q ^ 2 * (K + 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Q)
    linarith
  have hQ2K : 1 ≤ Q ^ 2 * (K + 2) := by
    have : 1 ≤ Q ^ 2 := by nlinarith
    nlinarith
  -- (i)
  have hpn : 180 * Q * p * n ≤ s := le_sqrt_of_sq (by positivity) F2
  have h1 : p * n * r ≤ 10 * a / (180 * Q) := by
    rw [hr, le_div_iff₀ (by positivity)]
    have : p * n * (10 * a / s) * (180 * Q) = 10 * a * ((180 * Q * p * n) / s) := by
      field_simp
    rw [this]
    have : 180 * Q * p * n / s ≤ 1 := by rw [div_le_one hs]; exact hpn
    nlinarith
  have i1 : 6 * Q ^ 3 * K * p * (p * n * r) ≤ Q ^ 2 * (K + 2) * (p * a) / 3 := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * Q ^ 3 * K * p by positivity)
    have e2 : 6 * Q ^ 3 * K * p * (10 * a / (180 * Q)) = Q ^ 2 * K * (p * a) / 3 := by
      field_simp; ring
    have : Q ^ 2 * K * (p * a) ≤ Q ^ 2 * (K + 2) * (p * a) := by
      apply mul_le_mul_of_nonneg_right _ hP
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Q)
    linarith
  -- (ii)
  have i2 : 2 * Q * K * p * (s * E1 * n) ≤ Q ^ 2 * (K + 2) * (p * a) / 3 := by
    have a1 := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 2 * Q * K * p by positivity)
    have a2 : 2 * Q * K * p * (1 / 6) ≤ Q ^ 2 * (K + 2) * (p * a) / 3 := by
      have : Q * K * p ≤ Q ^ 2 * (K + 2) * (p * a) := by
        have b1 : Q * K ≤ Q ^ 2 * (K + 2) := hQK
        have b2 : p ≤ p * a := by
          have := mul_le_mul_of_nonneg_left ha1 hp0.le; linarith
        calc Q * K * p ≤ Q ^ 2 * (K + 2) * p := mul_le_mul_of_nonneg_right b1 hp0.le
          _ ≤ Q ^ 2 * (K + 2) * (p * a) := mul_le_mul_of_nonneg_left b2 (by positivity)
      linarith
    linarith
  -- (iii)
  have hγsn : γ * sn ≤ 1 / 24 := by linarith
  have hγ1 : γ ≤ 1 / 24 := by nlinarith
  have i3 : γ * (2 * Q * K * p * n * (1 + 2 * Q * r) + s * E1 * n) ≤
      Q ^ 2 * (K + 2) * (p * a) / 3 := by
    have b1 : 2 * Q * K * p * n * (1 + 2 * Q * r) ≤ 4 * Q * K * p * n := by
      have : 0 ≤ 2 * Q * K * p * n := by positivity
      nlinarith
    have b2 : γ * (2 * Q * K * p * n * (1 + 2 * Q * r) + s * E1 * n) ≤
        γ * (4 * Q * K * p * n) + γ * (1 / 6) := by
      have := add_le_add b1 hE1
      have := mul_le_mul_of_nonneg_left this hγ0
      linarith
    have b3 : γ * n ≤ a / 24 := by
      rw [hnsn]
      have : γ * sn ^ 2 = (γ * sn) * sn := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hγsn (by linarith : (0 : ℝ) ≤ sn)
      linarith
    have b4 : γ * (4 * Q * K * p * n) ≤ Q ^ 2 * (K + 2) * (p * a) / 6 := by
      have : γ * (4 * Q * K * p * n) = 4 * Q * K * p * (γ * n) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 4 * Q * K * p by positivity)
      have c : Q * K * (p * a) ≤ Q ^ 2 * (K + 2) * (p * a) :=
        mul_le_mul_of_nonneg_right hQK hP
      have e3 : 4 * Q * K * p * (a / 24) = Q * K * (p * a) / 6 := by ring
      linarith
    have b5 : γ * (1 / 6) ≤ Q ^ 2 * (K + 2) * (p * a) / 6 := by
      have c1 : 1 ≤ p * a := le_trans hpsn (mul_le_mul_of_nonneg_left hasn hp0.le)
      have : 1 ≤ Q ^ 2 * (K + 2) * (p * a) := by
        have := mul_le_mul hQ2K c1 zero_le_one (by linarith)
        linarith
      have : γ * (1 / 6) ≤ 1 / 144 := by linarith
      linarith
    linarith
  linarith


end RBG

theorem solution (Q K p n L d r E1 : ℝ) (hQ1 : 1 ≤ Q) (hK : 0 ≤ K) (hp0 : 0 < p) (hn1 : 1 ≤ n)
    (hL1 : 1 ≤ L) (hd0 : 0 < d) (hr : r = 10 * Real.sqrt (n * L) / Real.sqrt d)
    (hrr : 2 * Q * r ≤ 1) (hE1 : Real.sqrt d * E1 * n ≤ 1 / 6) (hE10 : 0 ≤ E1)
    (hg : 24 * (300 * Q ^ 4 * (K + 2) * r) * Real.sqrt n ≤ 1)
    (F2 : (180 * Q * p * n) ^ 2 ≤ d) (hpsn : 1 ≤ p * Real.sqrt n) :
    3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * L)) +
      Real.sqrt d / 2 * (2 * Q * (r / Real.sqrt d) * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1 * (2 * Q * (K * p * n)) +
        300 * Q ^ 4 * (K + 2) * r *
          (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * (r / Real.sqrt d)) + n * E1)) ≤
      2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * L)) :=
  RBG.Ab_le Q K p n L d r E1 hQ1 hK hp0 hn1 hL1 hd0 hr hrr hE1 hE10 hg F2 hpsn
