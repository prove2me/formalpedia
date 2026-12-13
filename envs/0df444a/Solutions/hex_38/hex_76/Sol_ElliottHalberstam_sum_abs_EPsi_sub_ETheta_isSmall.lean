-- Prove2me | solution 1 for ElliottHalberstam.sum_abs_EPsi_sub_ETheta_isSmall
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:59.189829+00:00
-- url     : https://prove2.me/submissions/83ca06da-d5eb-4fe4-a134-8dee34c92809

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm
import Theorems.hex_b3.hex_cd.Thm_ElliottHalberstam_natLog_le
import Theorems.hex_d5.hex_54.Thm_ElliottHalberstam_sum_abs_EPsi_sub_ETheta_le
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {θ : ℝ} (hθ : θ < 1) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| ≤ C * x / Real.log x ^ A := by
  set θ' : ℝ := max θ (1 / 2) with hθ'
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  have hθ'half : 1 / 2 ≤ θ' := le_max_right _ _
  set δ : ℝ := 1 - θ' with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := 2 * A + 6) (by linarith) hδpos
  refine ⟨8 * K + 16, by positivity, fun x hx ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  set ℓ : ℝ := 2 + Real.log x with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlogℓ : Real.log x ≤ ℓ := by rw [hℓ]; linarith
  set Q : ℕ := ⌊x ^ θ⌋₊ with hQ
  set T : ℝ := ℓ ^ (A + 4) with hTdef
  have hT1 : 1 ≤ T := Real.one_le_rpow hℓ1 (by linarith)
  have hT0 : 0 < T := by linarith
  -- size of `Q`
  have hQθ : (Q : ℝ) ≤ x ^ θ' :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _))
  have hxθ'x : x ^ θ' ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hθ'1.le
  have hQx : (Q : ℝ) ≤ x := hQθ.trans hxθ'x
  have hlogQ : Real.log Q ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0]; simpa using hlogpos.le
    · exact Real.log_le_log (by exact_mod_cast hpos) hQx
  have hlog2Q : (Nat.log 2 Q : ℝ) ≤ 2 * Real.log x := natLog_le hx1 hQx
  -- the key power estimate: `ℓ^(A+6) x^θ' ≤ K x / ℓ^A`
  have hkey : ℓ ^ (A + 6) * x ^ θ' ≤ K * x / ℓ ^ A := by
    have h := hKb x hx1
    have e1 : ℓ ^ (2 * A + 6) = ℓ ^ (A + 6) * ℓ ^ A := by
      rw [← Real.rpow_add hℓ0]; congr 1; ring
    have e2 : x ^ δ * x ^ θ' = x := by
      rw [← Real.rpow_add hx0, hδ]; simp
    rw [e1] at h
    rw [le_div_iff₀ (by positivity)]
    calc ℓ ^ (A + 6) * x ^ θ' * ℓ ^ A = ℓ ^ (A + 6) * ℓ ^ A * x ^ θ' := by ring
      _ ≤ K * x ^ δ * x ^ θ' := mul_le_mul_of_nonneg_right h (by positivity)
      _ = K * x := by rw [mul_assoc, e2]
  have hℓA : x / ℓ ^ A ≤ x / Real.log x ^ A :=
    div_le_div_of_nonneg_left hx0.le (by positivity)
      (Real.rpow_le_rpow hlogpos.le hlogℓ hA.le)
  have hxℓA : 0 ≤ x / ℓ ^ A := by positivity
  have hb := sum_abs_EPsi_sub_ETheta_le hx1 Q hT0
  rw [← hℓ] at hb
  -- the three pieces
  have hℓ2 : ℓ ^ (2 : ℕ) = ℓ ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hℓ3 : ℓ ^ (3 : ℕ) = ℓ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have p1 : 2 * ℓ ^ 2 * (Q * (T + 1)) ≤ 4 * (ℓ ^ (A + 6) * x ^ θ') := by
    have hT2 : T + 1 ≤ 2 * T := by linarith
    have e : ℓ ^ (2 : ℕ) * T = ℓ ^ (A + 6) := by
      rw [hℓ2, hTdef, ← Real.rpow_add hℓ0]; congr 1; ring
    calc 2 * ℓ ^ 2 * (Q * (T + 1)) ≤ 2 * ℓ ^ 2 * (x ^ θ' * (2 * T)) := by gcongr
      _ = 4 * (ℓ ^ (2 : ℕ) * T * x ^ θ') := by ring
      _ = 4 * (ℓ ^ (A + 6) * x ^ θ') := by rw [e]
  have p2 : 2 * ℓ ^ 2 * (8 * x * ℓ ^ 2 / T) = 16 * (x / ℓ ^ A) := by
    have e : ℓ ^ (2 : ℕ) * ℓ ^ (2 : ℕ) * ℓ ^ A = T := by
      rw [hℓ2, hTdef, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; congr 1; ring
    have hℓApos : 0 < ℓ ^ A := by positivity
    rw [← e]
    field_simp
    ring
  have p3 : 2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) ≤
      4 * (ℓ ^ (A + 6) * x ^ θ') := by
    have hs : √x ≤ x ^ θ' := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hθ'half
    have h1 : (Nat.log 2 Q : ℝ) + 1 ≤ 2 * ℓ := by rw [hℓ]; linarith
    have h2 : 1 + Real.log Q ≤ ℓ := by rw [hℓ]; linarith
    have h3 : ℓ ^ (3 : ℕ) ≤ ℓ ^ (A + 6) := by
      rw [hℓ3]; exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    have hlogQ0 : 0 ≤ 1 + Real.log Q := by
      have : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
      linarith
    calc 2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q))
        ≤ 2 * x ^ θ' * ℓ * ((2 * ℓ) * ℓ) := by gcongr
      _ = 4 * (ℓ ^ (3 : ℕ) * x ^ θ') := by ring
      _ ≤ 4 * (ℓ ^ (A + 6) * x ^ θ') := by gcongr
  calc ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q|
      ≤ 2 * ℓ ^ 2 * (Q * (T + 1) + 8 * x * ℓ ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := hb
    _ = 2 * ℓ ^ 2 * (Q * (T + 1)) + 2 * ℓ ^ 2 * (8 * x * ℓ ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := by ring
    _ ≤ 4 * (K * x / ℓ ^ A) + 16 * (x / ℓ ^ A) + 4 * (K * x / ℓ ^ A) := by
        rw [p2]; linarith
    _ = (8 * K + 16) * (x / ℓ ^ A) := by ring
    _ ≤ (8 * K + 16) * (x / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left hℓA (by positivity)
    _ = (8 * K + 16) * x / Real.log x ^ A := by ring
