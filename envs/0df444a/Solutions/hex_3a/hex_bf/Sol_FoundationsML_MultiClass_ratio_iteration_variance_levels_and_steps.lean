-- Prove2me | solution 1 for FoundationsML.MultiClass.ratio_iteration_variance_levels_and_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:18:46.162554+00:00
-- url     : https://prove2.me/submissions/0236dcae-cd96-4d59-aaad-8e897eeb9ffc

import Mathlib

open Real

theorem solution (C ε : ℝ) (hC : 2 / ((2 : ℝ) ^ ((1 : ℝ) / 4) - 1) < C) (hε0 : 0 < ε)
    (hεC : ε ≤ (C ^ 4)⁻¹) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ k, r (k + 1) = min (C * Real.sqrt (r k * ε)) 1) :
    (∀ k : ℕ, r k = (C * Real.sqrt ε) ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹))) ∧
    (∀ k : ℕ, Real.sqrt (ε / r k) = C⁻¹ * (C * Real.sqrt ε) ^ (((2 : ℝ) ^ k)⁻¹)) ∧
    (∀ k : ℕ, (k : ℝ) ≤ Real.logb 2 (Real.logb 2 (1 / ε)) →
      ∑ i ∈ Finset.range (k + 1), Real.sqrt (ε / r i) ≤ 1 / 2) := by
  set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) with ht
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht2 : t ≤ 2 := by
    rw [ht]; calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hCpos : 0 < C := lt_trans (div_pos two_pos (by linarith)) hC
  have hC1 : 1 < C := by
    have : 2 / (t - 1) ≥ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
    linarith
  set q : ℝ := C * Real.sqrt ε with hq
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hq0 : 0 < q := mul_pos hCpos hsε
  -- `√ε ≤ C⁻²`, hence `q ≤ C⁻¹ < 1`
  have hsle : Real.sqrt ε ≤ (C ^ 2)⁻¹ := by
    rw [show (C ^ 2)⁻¹ = Real.sqrt ((C ^ 4)⁻¹) by
      rw [Real.sqrt_inv, show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hεC
  have hqC : q ≤ C⁻¹ := by
    rw [hq]; calc C * Real.sqrt ε ≤ C * (C ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsle hCpos.le
      _ = C⁻¹ := by field_simp
  have hq1 : q < 1 := lt_of_le_of_lt hqC (inv_lt_one_of_one_lt₀ hC1)
  have hε1 : ε < 1 := by
    have : (C ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hC1 (by norm_num))
    linarith
  -- part 1: closed form
  have h1 : ∀ k : ℕ, r k = q ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) := by
    intro k
    induction k with
    | zero => rw [hr0]; simp
    | succ k ih =>
      rw [hr k, ih]
      have hs : Real.sqrt (q ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) * ε) =
          q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
        congr 2; ring
      rw [hs]
      have he : C * (q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε) =
          q ^ (2 * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) := by
        rw [show C * (q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε) = q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * q by
          rw [hq]; ring, ← Real.rpow_add_one hq0.ne']
        congr 1; rw [pow_succ]; field_simp; ring
      rw [he]
      apply min_eq_left
      apply Real.rpow_le_one hq0.le hq1.le
      have : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
  -- part 2: γ_k
  have h2 : ∀ k : ℕ, Real.sqrt (ε / r k) = C⁻¹ * q ^ (((2 : ℝ) ^ k)⁻¹) := by
    intro k
    rw [h1 k, Real.sqrt_div' _ (by positivity), Real.sqrt_eq_rpow (q ^ _), ← Real.rpow_mul hq0.le]
    have hse : Real.sqrt ε = C⁻¹ * q := by rw [hq]; field_simp
    rw [hse, mul_div_assoc]
    congr 1
    rw [div_eq_iff (by positivity), ← Real.rpow_add hq0]
    conv_lhs => rw [← Real.rpow_one q]
    congr 1; ring
  refine ⟨h1, h2, ?_⟩
  -- part 3: the sum bound
  intro k hk
  set L : ℝ := Real.logb 2 (1 / ε) with hL
  have hL0 : 0 < L := by
    rw [hL]; apply Real.logb_pos (by norm_num); rw [one_div]; exact one_lt_inv₀ hε0 |>.2 hε1
  have h2k : (2 : ℝ) ^ k ≤ L := by
    have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hL0).1 hk
    rwa [Real.rpow_natCast] at this
  set u : ℝ := q ^ (((2 : ℝ) ^ k)⁻¹) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 _
  -- `u ≤ 2^{-1/4} = t⁻¹`
  have hqε : q ≤ ε ^ ((1 : ℝ) / 4) := by
    have hC4 : C ≤ ε ^ (-(1 : ℝ) / 4) := by
      have : C ^ 4 ≤ ε⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hε0]; exact hεC
      calc C = (C ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le]; norm_num
        _ ≤ (ε⁻¹) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        _ = ε ^ (-(1 : ℝ) / 4) := by
            rw [Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; congr 1; ring
    rw [hq, Real.sqrt_eq_rpow]
    calc C * ε ^ ((1 : ℝ) / 2) ≤ ε ^ (-(1 : ℝ) / 4) * ε ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hC4 (by positivity)
      _ = ε ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hε0]; norm_num
  have hut : u ≤ t⁻¹ := by
    have hA : u ≤ ε ^ ((1 : ℝ) / 4 * ((2 : ℝ) ^ k)⁻¹) := by
      rw [hu, Real.rpow_mul hε0.le]
      exact Real.rpow_le_rpow hq0.le hqε (by positivity)
    have hB : ε ^ ((1 : ℝ) / 4 * ((2 : ℝ) ^ k)⁻¹) ≤ ε ^ ((1 : ℝ) / 4 * L⁻¹) := by
      apply Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ (by positivity) h2k
    have hCc : ε ^ ((1 : ℝ) / 4 * L⁻¹) = t⁻¹ := by
      have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [Real.rpow_def_of_pos hε0, ht, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg, hL, Real.logb,
        show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv]]
      congr 1
      have : Real.log ε ≠ 0 := hlogε.ne
      field_simp
    linarith [hA, hB, hCc.le, hCc.ge]
  have hu1 : u < 1 := lt_of_le_of_lt hut (inv_lt_one_of_one_lt₀ ht1)
  -- termwise: `q^{2^{-i}} ≤ u^{k-i+1}`
  have hterm : ∀ i ∈ Finset.range (k + 1), q ^ (((2 : ℝ) ^ i)⁻¹) ≤ u ^ (k - i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : q ^ (((2 : ℝ) ^ i)⁻¹) = u ^ (2 ^ (k - i)) := by
      rw [hu, ← Real.rpow_mul_natCast hq0.le]
      congr 1
      push_cast
      rw [show (2 : ℝ) ^ k = 2 ^ i * 2 ^ (k - i) by rw [← pow_add, Nat.add_sub_cancel' hik]]
      field_simp
    rw [e]
    apply pow_le_pow_of_le_one hu0.le hu1.le
    exact Nat.lt_two_pow_self
  have hgeom : ∑ i ∈ Finset.range (k + 1), u ^ (k - i + 1) ≤ u / (1 - u) := by
    have hrefl : ∑ i ∈ Finset.range (k + 1), u ^ (k - i + 1) =
        ∑ j ∈ Finset.range (k + 1), u ^ (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j => u ^ (j + 1)) (k + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      congr 1
    have hg : ∑ j ∈ Finset.range (k + 1), u ^ (j + 1) = u * ∑ j ∈ Finset.range (k + 1), u ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hrefl, hg, le_div_iff₀ (by linarith), mul_assoc]
    have := geom_sum_mul u (k + 1)
    have hpow : 0 ≤ u ^ (k + 1) := by positivity
    nlinarith
  calc ∑ i ∈ Finset.range (k + 1), Real.sqrt (ε / r i)
      = C⁻¹ * ∑ i ∈ Finset.range (k + 1), q ^ (((2 : ℝ) ^ i)⁻¹) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => h2 i
    _ ≤ C⁻¹ * (u / (1 - u)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.sum_le_sum hterm).trans hgeom
    _ ≤ C⁻¹ * (t⁻¹ / (1 - t⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have ht' : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    _ = C⁻¹ / (t - 1) := by
        have : t ≠ 0 := by linarith
        have : t - 1 ≠ 0 := by linarith
        field_simp
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) two_pos, one_mul]
        rw [div_lt_iff₀ (by linarith)] at hC
        have : C⁻¹ * 2 ≤ C⁻¹ * (C * (t - 1)) := mul_le_mul_of_nonneg_left hC.le (by positivity)
        rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at this
        linarith
