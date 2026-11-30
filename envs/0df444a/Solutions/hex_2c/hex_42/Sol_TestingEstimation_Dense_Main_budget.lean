-- Prove2me | solution 1 for TestingEstimation.Dense.Main.budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:28:31.090922+00:00
-- url     : https://prove2.me/submissions/e3abcf6b-45b3-4126-9a5e-0b54822de04d

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace G5B

theorem logTwo_le_two_mul {x : ℝ} (hx : 0 < x) : logTwo x ≤ 2 * x := by
  unfold logTwo
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h2 : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ h2]
  have := Real.log_le_sub_one_of_pos hx
  nlinarith

theorem logTwo_mul' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : logTwo (x * y) = logTwo x + logTwo y := by
  unfold logTwo
  rw [Real.log_mul hx.ne' hy.ne']
  ring

theorem logTwo_nonneg' {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logTwo x := by
  unfold logTwo
  exact div_nonneg (Real.log_nonneg hx) (Real.log_pos (by norm_num)).le

theorem choose_two_le (n : ℕ) : (n.choose 2 : ℝ) ≤ (n:ℝ) ^ 2 := by
  have : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
  exact_mod_cast this

theorem pow_le_pow_X {X : ℝ} (hX : 1 ≤ X) {a b : ℕ} (h : a ≤ b) : X ^ a ≤ X ^ b :=
  pow_le_pow_right₀ hX h

end G5B

open G5B

set_option maxHeartbeats 1000000 in
theorem solution (C1 c C2 : ℝ) (h1 : 0 < C1) (hc : 0 < c) (h2 : 0 < C2) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (ε qv : ℝ) (s : ℕ) (Q : ℝ), 0 < ε → ε < 1 → 2 ≤ s →
      (s:ℝ) ≤ C1 * max 1 qv * logTwo (1/(ε/100)) → 1 ≤ Q →
      logTwo Q ≤ (((ε / (100 * (1 + 4 * (s.choose 2 : ℝ))))^2)⁻¹ + 1) * (3 * (s:ℝ)^2) →
      let θ : ℝ := ε / (24 * max C2 1)
      let L : ℝ := logTwo (Q * (s:ℝ)^2 / θ)
      let m : ℕ := ⌈c * (s:ℝ)^12 * (θ^6)⁻¹ * L^2⌉₊
      let N0 : ℕ := max (max ⌈c^2 * (s:ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ m) (2 * s^2)
      let T : ℕ := ⌈432 / ε^2⌉₊
      ((N0.choose 2 : ℕ) : ℝ) ≤ C * (max 1 qv + 1/ε)^d ∧
        (T : ℝ) * (m.choose 2 : ℝ) ≤ C * (max 1 qv + 1/ε)^d := by
  set A : ℝ := 200 * C1 + 1 with hA
  set M2 : ℝ := max C2 1 with hM2
  set B : ℝ := 1500000 * A ^ 6 + 48 * A ^ 2 * M2 with hB
  set F : ℝ := c * A ^ 12 * (24 * M2) ^ 6 * B ^ 2 + 1 with hF
  set G : ℝ := c ^ 2 * A ^ 24 * (24 * M2) ^ 13 * B ^ 4 + 1 with hG
  set H : ℝ := G + F + 2 * A ^ 2 with hH
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hM21 : 1 ≤ M2 := le_max_right _ _
  have hBpos : 0 < B := by positivity
  have hF1 : 1 ≤ F := by rw [hF]; have : 0 ≤ c * A ^ 12 * (24 * M2) ^ 6 * B ^ 2 := by positivity
                         linarith
  have hG1 : 1 ≤ G := by rw [hG]; have : 0 ≤ c ^ 2 * A ^ 24 * (24 * M2) ^ 13 * B ^ 4 := by positivity
                         linarith
  have hHpos : 0 < H := by rw [hH]; positivity
  clear_value A M2 B F G H
  refine ⟨H ^ 2 + 433 * F ^ 2, by positivity, 234, ?_⟩
  intro ε qv s Q hε hε1 hs2 hsle hQ1 hlogQ θ L m N0 T
  set X : ℝ := max 1 qv + 1 / ε with hX
  have hmax1 : 1 ≤ max 1 qv := le_max_left _ _
  have he1 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hXe : 1 / ε ≤ X := by rw [hX]; linarith
  have hXq : max 1 qv ≤ X := by rw [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith

  have hs : (s:ℝ) ≤ A * X ^ 2 := by
    have hlg : logTwo (1 / (ε / 100)) ≤ 200 * X := by
      have h := logTwo_le_two_mul (show 0 < 1 / (ε / 100) by positivity)
      have e : 1 / (ε / 100) = 100 * (1 / ε) := by field_simp
      rw [e] at h ⊢
      linarith
    have hlg0 : 0 ≤ logTwo (1 / (ε / 100)) := logTwo_nonneg' (by rw [le_div_iff₀ (by positivity)]; linarith)
    have h3 : C1 * max 1 qv * logTwo (1 / (ε / 100)) ≤ C1 * X * (200 * X) := by
      have hq0 : 0 ≤ C1 * max 1 qv := by positivity
      calc C1 * max 1 qv * logTwo (1 / (ε / 100)) ≤ C1 * max 1 qv * (200 * X) :=
            mul_le_mul_of_nonneg_left hlg hq0
        _ ≤ C1 * X * (200 * X) := by gcongr
    have h4 : C1 * X * (200 * X) ≤ A * X ^ 2 := by
      calc C1 * X * (200 * X) = 200 * C1 * X ^ 2 := by ring
        _ ≤ (200 * C1 + 1) * X ^ 2 := by gcongr; linarith
        _ = A * X ^ 2 := by rw [hA]
    linarith
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hs1 : (1:ℝ) ≤ s := by have : (2:ℝ) ≤ s := by exact_mod_cast hs2
                             linarith
  have hsq : (s:ℝ) ^ 2 ≤ (A * X ^ 2) ^ 2 := by gcongr

  have hW : 1 + 4 * (s.choose 2 : ℝ) ≤ 5 * (A * X ^ 2) ^ 2 := by
    have := choose_two_le s
    have : (1:ℝ) ≤ (s:ℝ) ^ 2 := one_le_pow₀ hs1
    linarith
  have hW0 : 0 < 1 + 4 * (s.choose 2 : ℝ) := by positivity
  have hginv : ((ε / (100 * (1 + 4 * (s.choose 2 : ℝ)))) ^ 2)⁻¹ ≤ 250000 * A ^ 4 * X ^ 10 := by
    have e : ((ε / (100 * (1 + 4 * (s.choose 2 : ℝ)))) ^ 2)⁻¹ =
        (100 * (1 + 4 * (s.choose 2 : ℝ)) * (1 / ε)) ^ 2 := by
      field_simp
    rw [e]
    calc (100 * (1 + 4 * (s.choose 2 : ℝ)) * (1 / ε)) ^ 2 ≤ (100 * (5 * (A * X ^ 2) ^ 2) * X) ^ 2 := by
          gcongr
      _ = 250000 * A ^ 4 * X ^ 10 := by ring
  have hAX : 1 ≤ A ^ 4 * X ^ 10 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hX1)
  have hlogQ' : logTwo Q ≤ 1500000 * A ^ 6 * X ^ 14 := by
    have h3 : (((ε / (100 * (1 + 4 * (s.choose 2 : ℝ)))) ^ 2)⁻¹ + 1) * (3 * (s:ℝ) ^ 2) ≤
        (2 * (250000 * A ^ 4 * X ^ 10)) * (3 * (A * X ^ 2) ^ 2) := by
      gcongr
      linarith
    have e : (2 * (250000 * A ^ 4 * X ^ 10)) * (3 * (A * X ^ 2) ^ 2) = 1500000 * A ^ 6 * X ^ 14 := by ring
    linarith

  have hθdef : θ = ε / (24 * M2) := rfl
  have hLdef : L = logTwo (Q * (s:ℝ) ^ 2 / θ) := rfl
  have hmdef : m = ⌈c * (s:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2⌉₊ := rfl
  have hN0def : N0 = max (max ⌈c ^ 2 * (s:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4⌉₊ m) (2 * s ^ 2) := rfl
  have hTdef : T = ⌈432 / ε ^ 2⌉₊ := rfl
  clear_value θ L m N0 T X
  have hθpos : 0 < θ := by rw [hθdef]; positivity
  have hθinv : 1 / θ ≤ 24 * M2 * X := by
    rw [hθdef, one_div_div]
    calc 24 * M2 / ε = 24 * M2 * (1 / ε) := by ring
      _ ≤ 24 * M2 * X := by gcongr
  have hθinv0 : 0 ≤ 1 / θ := by positivity

  have hL0 : 0 ≤ L := by
    rw [hLdef]; apply logTwo_nonneg'
    have ht1 : (1:ℝ) ≤ 1 / θ := by
      rw [hθdef, one_div_div, le_div_iff₀ hε]; linarith only [hε1, hM21]
    have ht2 : (1:ℝ) ≤ (s:ℝ) ^ 2 := one_le_pow₀ hs1
    have e : Q * (s:ℝ) ^ 2 / θ = Q * (s:ℝ) ^ 2 * (1 / θ) := by ring
    rw [e]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 ht2) ht1
  have hLB : L ≤ B * X ^ 14 := by
    rw [hLdef]
    have e : Q * (s:ℝ) ^ 2 / θ = Q * ((s:ℝ) ^ 2 * (1 / θ)) := by ring
    rw [e, logTwo_mul' (by linarith) (by positivity)]
    have h3 := logTwo_le_two_mul (show 0 < (s:ℝ) ^ 2 * (1 / θ) by positivity)
    have h4 : 2 * ((s:ℝ) ^ 2 * (1 / θ)) ≤ 2 * ((A * X ^ 2) ^ 2 * (24 * M2 * X)) := by gcongr
    have h5 : 2 * ((A * X ^ 2) ^ 2 * (24 * M2 * X)) ≤ 48 * A ^ 2 * M2 * X ^ 14 := by
      have e2 : 2 * ((A * X ^ 2) ^ 2 * (24 * M2 * X)) = 48 * A ^ 2 * M2 * X ^ 5 := by ring
      rw [e2]
      have : X ^ 5 ≤ X ^ 14 := pow_le_pow_X hX1 (by norm_num)
      gcongr
    have e3 : B * X ^ 14 = 1500000 * A ^ 6 * X ^ 14 + 48 * A ^ 2 * M2 * X ^ 14 := by rw [hB]; ring
    linarith

  have hm : (m:ℝ) ≤ F * X ^ 58 := by
    have hc1 := Nat.ceil_lt_add_one (show 0 ≤ c * (s:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2 by positivity)
    rw [← hmdef] at hc1
    have hb : c * (s:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2 ≤ c * (A * X ^ 2) ^ 12 * (24 * M2 * X) ^ 6 * (B * X ^ 14) ^ 2 := by
      have e : (θ ^ 6)⁻¹ = (1 / θ) ^ 6 := by rw [one_div, inv_pow]
      rw [e]
      gcongr
    have e2 : c * (A * X ^ 2) ^ 12 * (24 * M2 * X) ^ 6 * (B * X ^ 14) ^ 2 =
        (c * A ^ 12 * (24 * M2) ^ 6 * B ^ 2) * X ^ 58 := by ring
    have hX58 : 1 ≤ X ^ 58 := one_le_pow₀ hX1
    have e3 : F * X ^ 58 = (c * A ^ 12 * (24 * M2) ^ 6 * B ^ 2) * X ^ 58 + X ^ 58 := by rw [hF]; ring
    linarith
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _

  have hthr : (⌈c ^ 2 * (s:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4⌉₊ : ℝ) ≤ G * X ^ 117 := by
    have hc1 := Nat.ceil_lt_add_one (show 0 ≤ c ^ 2 * (s:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4 by positivity)
    have hb : c ^ 2 * (s:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4 ≤
        c ^ 2 * (A * X ^ 2) ^ 24 * (24 * M2 * X) ^ 13 * (B * X ^ 14) ^ 4 := by
      have e : (θ ^ 13)⁻¹ = (1 / θ) ^ 13 := by rw [one_div, inv_pow]
      rw [e]
      gcongr
    have e2 : c ^ 2 * (A * X ^ 2) ^ 24 * (24 * M2 * X) ^ 13 * (B * X ^ 14) ^ 4 =
        (c ^ 2 * A ^ 24 * (24 * M2) ^ 13 * B ^ 4) * X ^ 117 := by ring
    have hX : 1 ≤ X ^ 117 := one_le_pow₀ hX1
    have e3 : G * X ^ 117 = (c ^ 2 * A ^ 24 * (24 * M2) ^ 13 * B ^ 4) * X ^ 117 + X ^ 117 := by rw [hG]; ring
    linarith
  have hN0 : (N0:ℝ) ≤ H * X ^ 117 := by
    rw [hN0def]
    push_cast
    have hmX : (m:ℝ) ≤ F * X ^ 117 := by
      have : X ^ 58 ≤ X ^ 117 := pow_le_pow_X hX1 (by norm_num)
      calc (m:ℝ) ≤ F * X ^ 58 := hm
        _ ≤ F * X ^ 117 := by gcongr
    have hsX : 2 * (s:ℝ) ^ 2 ≤ 2 * A ^ 2 * X ^ 117 := by
      have : X ^ 4 ≤ X ^ 117 := pow_le_pow_X hX1 (by norm_num)
      calc 2 * (s:ℝ) ^ 2 ≤ 2 * (A * X ^ 2) ^ 2 := by gcongr
        _ = 2 * A ^ 2 * X ^ 4 := by ring
        _ ≤ 2 * A ^ 2 * X ^ 117 := by gcongr
    have h0 : (0:ℝ) ≤ (⌈c ^ 2 * (s:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4⌉₊ : ℝ) := Nat.cast_nonneg _
    have e : H * X ^ 117 = G * X ^ 117 + F * X ^ 117 + 2 * A ^ 2 * X ^ 117 := by rw [hH]; ring
    have hFX : 0 ≤ F * X ^ 117 := by positivity
    have hGX : 0 ≤ G * X ^ 117 := by positivity
    have hAX2 : 0 ≤ 2 * A ^ 2 * X ^ 117 := by positivity
    apply max_le (max_le _ _) <;> linarith
  have hN00 : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
  constructor
  · have hc2 := choose_two_le N0
    calc ((N0.choose 2 : ℕ) : ℝ) ≤ (N0:ℝ) ^ 2 := hc2
      _ ≤ (H * X ^ 117) ^ 2 := by gcongr
      _ = H ^ 2 * X ^ 234 := by ring
      _ ≤ (H ^ 2 + 433 * F ^ 2) * X ^ 234 := by
          have h0 : 0 ≤ 433 * F ^ 2 * X ^ 234 := by positivity
          have e : (H ^ 2 + 433 * F ^ 2) * X ^ 234 = H ^ 2 * X ^ 234 + 433 * F ^ 2 * X ^ 234 := by ring
          linarith only [h0, e]
  · have hT : (T:ℝ) ≤ 433 * X ^ 2 := by
      have hc1 := Nat.ceil_lt_add_one (show 0 ≤ 432 / ε ^ 2 by positivity)
      rw [← hTdef] at hc1
      have e : 432 / ε ^ 2 = 432 * (1 / ε) ^ 2 := by field_simp
      have h3 : 432 * (1 / ε) ^ 2 ≤ 432 * X ^ 2 := by gcongr
      have : (1:ℝ) ≤ X ^ 2 := one_le_pow₀ hX1
      linarith
    have hc2 := choose_two_le m
    have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
    calc (T:ℝ) * (m.choose 2 : ℝ) ≤ (433 * X ^ 2) * (F * X ^ 58) ^ 2 := by
          apply mul_le_mul hT (hc2.trans (by gcongr)) (Nat.cast_nonneg _) (by positivity)
      _ = 433 * F ^ 2 * X ^ 118 := by ring
      _ ≤ 433 * F ^ 2 * X ^ 234 := by
          have : X ^ 118 ≤ X ^ 234 := pow_le_pow_X hX1 (by norm_num)
          gcongr
      _ ≤ (H ^ 2 + 433 * F ^ 2) * X ^ 234 := by
          have h0 : 0 ≤ H ^ 2 * X ^ 234 := by positivity
          have e : (H ^ 2 + 433 * F ^ 2) * X ^ 234 = H ^ 2 * X ^ 234 + 433 * F ^ 2 * X ^ 234 := by ring
          linarith only [h0, e]
