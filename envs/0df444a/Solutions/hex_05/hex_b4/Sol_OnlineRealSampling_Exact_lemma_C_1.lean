-- Prove2me | solution 1 for OnlineRealSampling.Exact.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:42.767702+00:00
-- url     : https://prove2.me/submissions/ba975ce6-9fbc-4b1d-a539-7b9ec15637f3

import Mathlib
import Definitions.hex_64.hex_39.Def_OnlineRealSampling_Exact_Oracle

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F15C1

lemma max_pos' (x : ℝ) : 0 < max x (Real.exp 1) := lt_max_of_lt_right (Real.exp_pos 1)

lemma one_le_slog (x : ℝ) : 1 ≤ slog x := by
  unfold slog
  rw [Real.le_log_iff_exp_le (max_pos' x)]
  exact le_max_right _ _

lemma slog_zero : slog 0 = 1 := by
  unfold slog
  rw [max_eq_right (Real.exp_pos 1).le, Real.log_exp]

lemma slog_mono {x y : ℝ} (h : x ≤ y) : slog x ≤ slog y := by
  unfold slog
  exact Real.log_le_log (max_pos' x) (max_le_max h le_rfl)

lemma slog_le_rpow (k : ℝ) (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    slog x ≤ (1 + 4 * k) * x ^ (1 / (4 * k)) := by
  have hε : 0 < 1 / (4 * k) := by positivity
  have hxe : 1 ≤ x ^ (1 / (4 * k)) := Real.one_le_rpow hx hε.le
  by_cases hxe' : x ≤ Real.exp 1
  · unfold slog
    rw [max_eq_right hxe', Real.log_exp]
    nlinarith
  · push Not at hxe'
    unfold slog
    rw [max_eq_left hxe'.le]
    have := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ x) hε
    have e : x ^ (1 / (4 * k)) / (1 / (4 * k)) = 4 * k * x ^ (1 / (4 * k)) := by
      field_simp
    rw [e] at this
    nlinarith

lemma slog_pow_le (k : ℝ) (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    slog x ^ k ≤ (1 + 4 * k) ^ k * x ^ (1 / 4 : ℝ) := by
  have h1 := slog_le_rpow k hk hx
  have h0 : 0 ≤ slog x := le_trans zero_le_one (one_le_slog x)
  calc slog x ^ k ≤ ((1 + 4 * k) * x ^ (1 / (4 * k))) ^ k :=
        Real.rpow_le_rpow h0 h1 (by linarith)
    _ = (1 + 4 * k) ^ k * (x ^ (1 / (4 * k))) ^ k := by
        rw [Real.mul_rpow (by linarith) (by positivity)]
    _ = (1 + 4 * k) ^ k * x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by linarith)]
        congr 2
        field_simp

lemma slog_sq_le (i : ℝ) (hi : 0 ≤ i) : slog ((i + 2) ^ 2) ≤ 6 * slog i := by
  have h4 : Real.exp 1 ≤ (i + 2) ^ 2 := by
    have := Real.exp_one_lt_d9; nlinarith
  unfold slog
  rw [max_eq_left h4, Real.log_pow]
  have hle : i + 2 ≤ 3 * max i (Real.exp 1) := by
    rcases le_total i (Real.exp 1) with h | h
    · rw [max_eq_right h]; have := Real.add_one_le_exp 1; nlinarith
    · rw [max_eq_left h]; have := Real.add_one_le_exp 1; nlinarith
  have hlog : Real.log (i + 2) ≤ Real.log 3 + Real.log (max i (Real.exp 1)) := by
    rw [← Real.log_mul (by norm_num) (max_pos' i).ne']
    exact Real.log_le_log (by linarith) hle
  have h3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 2
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_gt_d9
    nlinarith
  have := one_le_slog i
  unfold slog at this
  push_cast
  nlinarith

end F15C1

open F15C1 in
theorem solution (C k : ℝ) (hC : 1 ≤ C) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ → ℝ → ℝ,
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ h x y) →
      (∀ x x' y : ℝ, 0 ≤ x → x ≤ x' → 0 ≤ y → h x y ≤ h x' y) →
      (∀ x y y' : ℝ, 0 ≤ x → 0 ≤ y → y ≤ y' → h x y ≤ h x y') →
      (∀ x y x' y' : ℝ, 0 ≤ x' → x' ≤ x → 0 ≤ y' → y' ≤ y →
        h x y ≤ C * ((slog x * slog y) / (slog x' * slog y')) ^ k * h x' y') →
      ∀ a : ℕ → ℝ, (∀ i, 0 ≤ a i) → HasSum a 1 →
        ∑' i : ℕ, ENNReal.ofReal (a i * h i (1 / a i)) ≤
          ENNReal.ofReal c * ∑' i : ℕ, ENNReal.ofReal (a i * h i i) := by
  set B : ℝ := (1 + 4 * k) ^ k with hB
  have hB0 : 0 ≤ B := by positivity
  have hsum : Summable (fun i : ℕ => ((i : ℝ) + 2) ^ (-5 / 4 : ℝ)) := by
    have := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-5/4:ℝ) < -1))
    simpa using this
  set S : ℝ := ∑' i : ℕ, ((i : ℝ) + 2) ^ (-5 / 4 : ℝ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg (fun i => by positivity)
  set c1 : ℝ := C * 6 ^ k
  set c2 : ℝ := C * B ^ 2 * S
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  refine ⟨c1 + c2, by linarith, ?_⟩
  intro h hnn hmx hmy hrat a ha hA
  have ha1 : ∀ i, a i ≤ 1 := fun i => by
    have := le_hasSum hA i (fun j _ => ha j); simpa using this
  have h00 : 0 ≤ h 0 0 := hnn 0 0 le_rfl le_rfl
  -- pointwise bound
  have key : ∀ i : ℕ, a i * h i (1 / a i) ≤
      c1 * (a i * h i i) + C * B ^ 2 * h 0 0 * ((i : ℝ) + 2) ^ (-5 / 4 : ℝ) := by
    intro i
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hii : 0 ≤ h i i := hnn _ _ hi0 hi0
    have t1 : 0 ≤ c1 * (a i * h i i) := by have := ha i; positivity
    have t2 : 0 ≤ C * B ^ 2 * h 0 0 * ((i : ℝ) + 2) ^ (-5 / 4 : ℝ) := by positivity
    rcases (ha i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; linarith
    set u : ℝ := (i : ℝ) + 2 with hu
    have hu2 : 2 ≤ u := by linarith
    have hu0 : 0 < u := by linarith
    by_cases hcase : u ^ (-2 : ℝ) ≤ a i
    · -- 1/a ≤ u^2
      have hy : 1 / a i ≤ u ^ 2 := by
        rw [div_le_iff₀ hpos]
        have : u ^ (-2 : ℝ) * u ^ 2 = 1 := by
          rw [Real.rpow_neg hu0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          field_simp
        nlinarith [sq_nonneg u]
      have e1 : h i (1 / a i) ≤ h i (u ^ 2) := hmy _ _ _ hi0 (by positivity) hy
      have e2 := hrat (i : ℝ) (u ^ 2) i i hi0 le_rfl hi0 (by nlinarith)
      have hsl : 1 ≤ slog (i : ℝ) := one_le_slog _
      have hrat' : (slog (i : ℝ) * slog (u ^ 2)) / (slog (i : ℝ) * slog (i : ℝ)) ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        have := slog_sq_le i hi0
        nlinarith
      have hr0 : 0 ≤ (slog (i : ℝ) * slog (u ^ 2)) / (slog (i : ℝ) * slog (i : ℝ)) := by
        have := one_le_slog (u ^ 2); positivity
      have e3 : ((slog (i : ℝ) * slog (u ^ 2)) / (slog (i : ℝ) * slog (i : ℝ))) ^ k ≤ 6 ^ k :=
        Real.rpow_le_rpow hr0 hrat' (by linarith)
      have : h i (1 / a i) ≤ c1 * h i i := by
        calc h i (1 / a i) ≤ h i (u ^ 2) := e1
          _ ≤ C * ((slog (i : ℝ) * slog (u ^ 2)) / (slog (i : ℝ) * slog (i : ℝ))) ^ k * h i i := e2
          _ ≤ C * 6 ^ k * h i i := by gcongr
      have := mul_le_mul_of_nonneg_left this (ha i)
      nlinarith
    · push Not at hcase
      have e2 := hrat (i : ℝ) (1 / a i) 0 0 le_rfl hi0 le_rfl (by positivity)
      rw [slog_zero, mul_one, div_one] at e2
      have hy1 : 1 ≤ 1 / a i := by rw [le_div_iff₀ hpos]; linarith [ha1 i]
      have hs1 := slog_pow_le k hk hy1
      have hs2 : slog (i : ℝ) ^ k ≤ B * u ^ (1 / 4 : ℝ) :=
        le_trans (Real.rpow_le_rpow (by linarith [one_le_slog (i:ℝ)])
          (slog_mono (by linarith : (i:ℝ) ≤ u)) (by linarith))
          (slog_pow_le k hk (by linarith))
      have hmul : (slog (i : ℝ) * slog (1 / a i)) ^ k = slog (i : ℝ) ^ k * slog (1 / a i) ^ k :=
        Real.mul_rpow (by linarith [one_le_slog (i:ℝ)]) (by linarith [one_le_slog (1 / a i)])
      -- a * (1/a)^(1/4) = a^(3/4) ≤ u^(-3/2)
      have hpow : a i * (1 / a i) ^ (1 / 4 : ℝ) = a i ^ (3 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow hpos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hpos.le]
        conv_lhs => arg 1; rw [← Real.rpow_one (a i)]
        rw [← Real.rpow_add hpos]; norm_num
      have h34 : a i ^ (3 / 4 : ℝ) ≤ u ^ (-3 / 2 : ℝ) := by
        calc a i ^ (3 / 4 : ℝ) ≤ (u ^ (-2 : ℝ)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow hpos.le hcase.le (by norm_num)
          _ = u ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_mul hu0.le]; norm_num
      have hfin : u ^ (-3 / 2 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (-5 / 4 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num
      have hsA : 0 ≤ slog (1 / a i) ^ k := by
        have := one_le_slog (1 / a i); positivity
      have hsI : 0 ≤ slog (i : ℝ) ^ k := by
        have := one_le_slog (i : ℝ); positivity
      have hU : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
      have hV : 0 ≤ (1 / a i) ^ (1 / 4 : ℝ) := by positivity
      calc a i * h i (1 / a i)
          ≤ a i * (C * (slog (i : ℝ) ^ k * slog (1 / a i) ^ k) * h 0 0) := by
            rw [← hmul]; exact mul_le_mul_of_nonneg_left e2 (ha i)
        _ ≤ a i * (C * ((B * u ^ (1 / 4 : ℝ)) * (B * (1 / a i) ^ (1 / 4 : ℝ))) * h 0 0) := by
            gcongr
        _ = C * B ^ 2 * h 0 0 * ((a i * (1 / a i) ^ (1 / 4 : ℝ)) * u ^ (1 / 4 : ℝ)) := by ring
        _ ≤ C * B ^ 2 * h 0 0 * (u ^ (-3 / 2 : ℝ) * u ^ (1 / 4 : ℝ)) := by
            rw [hpow]; gcongr
        _ = C * B ^ 2 * h 0 0 * u ^ (-5 / 4 : ℝ) := by rw [hfin]
        _ ≤ _ := by linarith
  -- h 0 0 ≤ ∑ a_i h(i,i)
  have hH : ENNReal.ofReal (h 0 0) ≤ ∑' i : ℕ, ENNReal.ofReal (a i * h i i) := by
    have hsa : ∑' i : ℕ, ENNReal.ofReal (a i) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg ha hA.summable, hA.tsum_eq, ENNReal.ofReal_one]
    calc ENNReal.ofReal (h 0 0) = ∑' i : ℕ, ENNReal.ofReal (h 0 0) * ENNReal.ofReal (a i) := by
          rw [ENNReal.tsum_mul_left, hsa, mul_one]
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (a i * h i i) := by
          refine ENNReal.tsum_le_tsum (fun i => ?_)
          rw [← ENNReal.ofReal_mul h00]
          apply ENNReal.ofReal_le_ofReal
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have : h 0 0 ≤ h i i :=
            le_trans (hmy 0 0 i le_rfl le_rfl hi0) (hmx 0 i i le_rfl hi0 hi0)
          nlinarith [ha i]
  set H := ∑' i : ℕ, ENNReal.ofReal (a i * h i i)
  have hSe : ∑' i : ℕ, ENNReal.ofReal (((i : ℝ) + 2) ^ (-5 / 4 : ℝ)) = ENNReal.ofReal S := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum]
  calc ∑' i : ℕ, ENNReal.ofReal (a i * h i (1 / a i))
      ≤ ∑' i : ℕ, (ENNReal.ofReal c1 * ENNReal.ofReal (a i * h i i) +
          ENNReal.ofReal (C * B ^ 2 * h 0 0) * ENNReal.ofReal (((i : ℝ) + 2) ^ (-5 / 4 : ℝ))) := by
        refine ENNReal.tsum_le_tsum (fun i => ?_)
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        rw [← ENNReal.ofReal_mul hc1.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by have := hnn i i hi0 hi0; have := ha i; positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (key i)
    _ = ENNReal.ofReal c1 * H + ENNReal.ofReal (C * B ^ 2 * h 0 0) * ENNReal.ofReal S := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hSe]
    _ = ENNReal.ofReal c1 * H + ENNReal.ofReal c2 * ENNReal.ofReal (h 0 0) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc2]
        congr 2; ring
    _ ≤ ENNReal.ofReal c1 * H + ENNReal.ofReal c2 * H := by gcongr
    _ = ENNReal.ofReal (c1 + c2) * H := by
        rw [ENNReal.ofReal_add hc1.le hc2, add_mul]
