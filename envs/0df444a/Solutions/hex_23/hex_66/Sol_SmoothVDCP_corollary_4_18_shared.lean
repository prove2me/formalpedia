-- Prove2me | solution 1 for SmoothVDCP.corollary_4_18_shared
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T23:25:36.946339+00:00
-- url     : https://prove2.me/submissions/da06fe47-e47f-46a0-9d03-36767a586d0d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2a.hex_9d.Def_SmoothVDCP_SampleFamily
import Theorems.hex_2a.hex_c5.Thm_SmoothVDCP_theorem_4_16_shared
import Theorems.hex_de.hex_c8.Thm_SmoothVDCP_amplify_majority
import Theorems.hex_20.hex_77.Thm_SmoothVDCP_corollary_4_17_cost

open SmoothVDCP

/-- `(1/2)^⌈log₂(1/ε)⌉ ≤ ε` for `0 < ε`. -/
lemma half_pow_ceil_logb_le (ε : ℝ) (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ ⌈Real.logb 2 (1 / ε)⌉₊ ≤ ε := by
  set t := ⌈Real.logb 2 (1 / ε)⌉₊
  have ht : Real.logb 2 (1 / ε) ≤ t := Nat.le_ceil _
  have h2t : 1 / ε ≤ (2 : ℝ) ^ (t : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
  rw [Real.rpow_natCast] at h2t
  rw [div_pow, one_pow]
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at h2t
  linarith [mul_comm ε ((2 : ℝ) ^ t)]

/-- `⌈log₂(1/ε)⌉ + 1 ≤ 2 log₂(2/ε)` and `1 ≤ log₂(2/ε)` for `0 < ε < 1`. -/
lemma ceil_logb_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ Real.logb 2 (2 / ε) ∧
      (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) + 1 ≤ 2 * Real.logb 2 (2 / ε) := by
  have hsplit : Real.logb 2 (2 / ε) = 1 + Real.logb 2 (1 / ε) := by
    rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
  have hpos : 0 ≤ Real.logb 2 (1 / ε) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hceil : (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) < Real.logb 2 (1 / ε) + 1 := Nat.ceil_lt_add_one hpos
  constructor <;> linarith

/-- The real-number core of the reduction: with `t + 1 ≤ 2 Lg`, `X ≤ n^{C₀α} B^{C₀β}` and
`E = D·6^D`, the quantity `D (3(t+1))^D X^{PD}` is at most
`n^{Cα} B^{Cβ} Lg^C` with `C = P D C₀ + D + E`. -/
lemma final_ineq (n B Lg X α β C₀ E : ℝ) (D P t : ℕ) (hn1 : 1 ≤ n) (hB2 : 2 ≤ B)
    (hLg1 : 1 ≤ Lg) (htLg : (t : ℝ) + 1 ≤ 2 * Lg) (hX0 : 0 ≤ X)
    (hXY : X ≤ n ^ (C₀ * α) * B ^ (C₀ * β)) (hα0 : 0 ≤ α) (hβ1 : 1 ≤ β) (hC₀ : 0 < C₀)
    (hE : E = D * 6 ^ D) (hD1 : 1 ≤ D) :
    (D : ℝ) * (3 * ((t : ℝ) + 1)) ^ D * X ^ (P * D) ≤
      n ^ (((P : ℝ) * D * C₀ + D + E) * α) * B ^ (((P : ℝ) * D * C₀ + D + E) * β) *
        Lg ^ ((P : ℝ) * D * C₀ + D + E) := by
  have hEpos : 0 < E := by rw [hE]; positivity
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have key : ∀ (a x : ℝ) (k : ℕ), 0 ≤ a → (a ^ x) ^ k = a ^ ((k : ℝ) * x) := by
    intro a x k ha; rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm]
  have h3 : (3 * ((t : ℝ) + 1)) ^ D ≤ (6 : ℝ) ^ D * Lg ^ D := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have h4 : X ^ (P * D) ≤ (n ^ (C₀ * α) * B ^ (C₀ * β)) ^ (P * D) := pow_le_pow_left₀ hX0 hXY _
  have h5 : (n ^ (C₀ * α) * B ^ (C₀ * β)) ^ (P * D) =
      n ^ (((P : ℝ) * D * C₀) * α) * B ^ (((P : ℝ) * D * C₀) * β) := by
    rw [mul_pow, key _ _ _ (by linarith), key _ _ _ (by linarith)]
    push_cast
    congr 2 <;> ring
  have h6 : (D : ℝ) * 6 ^ D ≤ B ^ (E * β) := by
    have hEβ : E ≤ E * β := le_mul_of_one_le_right hEpos.le hβ1
    have hl : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    calc (D : ℝ) * 6 ^ D = E := hE.symm
      _ ≤ (2 : ℝ) ^ E := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
          have h1 := Real.add_one_le_exp (E * Real.log 2 - Real.log 2 * E + E * 0.69)
          have h2 : Real.exp (E * 0.69) ≤ Real.exp (E * Real.log 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h3 : E * 0.69 + 1 ≤ Real.exp (E * 0.69) := by
            have := Real.add_one_le_exp (E * 0.69); linarith
          -- E ≤ exp(0.69 E) needs a sharper bound than 1 + x; use exp x ≥ 1 + x + x²/2
          have h4 : 1 + E * 0.69 + (E * 0.69) ^ 2 / 2 ≤ Real.exp (E * 0.69) := by
            have := Real.quadratic_le_exp_of_nonneg (x := E * 0.69) (by positivity)
            linarith
          nlinarith [h2, h4, sq_nonneg (E * 0.69 - 1)]
      _ ≤ (2 : ℝ) ^ (E * β) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hEβ
      _ ≤ B ^ (E * β) := Real.rpow_le_rpow (by norm_num) hB2 (by positivity)
  have hnexp : n ^ (((P : ℝ) * D * C₀) * α) ≤ n ^ (((P : ℝ) * D * C₀ + D + E) * α) := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    apply mul_le_mul_of_nonneg_right _ hα0
    linarith
  have hBexp : B ^ (((P : ℝ) * D * C₀) * β) * B ^ (E * β) ≤
      B ^ (((P : ℝ) * D * C₀ + D + E) * β) := by
    rw [← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    nlinarith
  have hLgexp : Lg ^ D ≤ Lg ^ ((P : ℝ) * D * C₀ + D + E) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hLg1
    have : 0 ≤ (P : ℝ) * D * C₀ := by positivity
    linarith
  have hn0 : 0 ≤ n ^ (((P : ℝ) * D * C₀) * α) := by positivity
  have hB0 : 0 ≤ B ^ (((P : ℝ) * D * C₀) * β) := by positivity
  calc (D : ℝ) * (3 * ((t : ℝ) + 1)) ^ D * X ^ (P * D)
      ≤ (D : ℝ) * ((6 : ℝ) ^ D * Lg ^ D) * (n ^ (C₀ * α) * B ^ (C₀ * β)) ^ (P * D) := by
        gcongr
    _ = ((D : ℝ) * 6 ^ D) * n ^ (((P : ℝ) * D * C₀) * α) *
          B ^ (((P : ℝ) * D * C₀) * β) * Lg ^ D := by rw [h5]; ring
    _ ≤ B ^ (E * β) * n ^ (((P : ℝ) * D * C₀ + D + E) * α) *
          B ^ (((P : ℝ) * D * C₀) * β) * Lg ^ ((P : ℝ) * D * C₀ + D + E) := by gcongr
    _ = n ^ (((P : ℝ) * D * C₀ + D + E) * α) *
          (B ^ (((P : ℝ) * D * C₀) * β) * B ^ (E * β)) * Lg ^ ((P : ℝ) * D * C₀ + D + E) := by
        ring
    _ ≤ _ := by gcongr

theorem solution :
    ∃ F : SampleFamily, F.Uniform ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ (n q B : ℕ) [NeZero q] (ε : ℝ), 1 ≤ n → 1 < q → IsSmooth B q → 0 < ε → ε < 1 →
          let t := ⌈Real.logb 2 (1 / ε)⌉₊
          let bound : ℝ := (n : ℝ) ^ (C * (B : ℝ) ^ (1 + c) * Real.log q) *
            (B : ℝ) ^ (C * (B : ℝ) ^ (2 + c) * Real.log q) * Real.logb 2 (2 / ε) ^ C
          (∀ s : Fin n → ZMod q, 1 - ε ≤ F.successProb n q t s) ∧
            (F.samples n q t : ℝ) ≤ bound ∧ (F.size n q t : ℝ) ≤ bound := by
  obtain ⟨F₀, K, hU₀, hA⟩ := theorem_4_16_shared
  obtain ⟨F, K₂, hU, hB⟩ := amplify_majority F₀ hU₀
  refine ⟨F, hU, ?_⟩
  intro c hc
  obtain ⟨C₀, hC₀, hC⟩ := corollary_4_17_cost c hc
  -- constants
  set D : ℕ := K₂ + 1 with hD
  set P : ℕ := K + 1 with hP
  set E : ℝ := (D : ℝ) * 6 ^ D with hE
  have hD1 : 1 ≤ D := by omega
  have hEpos : 0 < E := by positivity
  refine ⟨(P : ℝ) * D * C₀ + D + E, by positivity, ?_⟩
  intro n q B _ ε hn hq hBs hε0 hε1
  -- the shared quantities
  obtain ⟨hLg1, htLg⟩ := ceil_logb_bounds ε hε0 hε1
  set t := ⌈Real.logb 2 (1 / ε)⌉₊ with ht
  set Lg := Real.logb 2 (2 / ε) with hLg
  -- B ≥ 2
  have hB2 : 2 ≤ B := by
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    exact hp.two_le.trans (hBs p hp hpq)
  -- the child statements at this (n, q)
  have hAn := hA n q hn hq
  have hBn := hB n q t hn hq
  have hCn := hC n q B hn hq hBs
  simp only at hAn hCn
  obtain ⟨hsucc₀, hs₀, hz₀⟩ := hAn
  obtain ⟨himp, hs, hz⟩ := hBn
  set M : ℕ := ∏ p ∈ q.primeFactors,
            (8 * p * (n + 1) * ∏ d ∈ Finset.Ico 2 p,
              ((n + 1) ^ (Nat.gcd d (p - 1) * Nat.clog 2 (Nat.gcd d (p - 1) + 1)) *
                Nat.gcd d (p - 1) ^ (Nat.gcd d (p - 1) * (Nat.gcd d (p - 1) - 1) / 2 *
                  Nat.clog 2 (Nat.gcd d (p - 1) + 1)))) ^ q.factorization p with hM
  -- M ≥ 1
  have hM1 : 1 ≤ M := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [hM, Finset.prod_ne_zero_iff]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    apply pow_ne_zero
    refine mul_ne_zero (by have := hpp.pos; positivity) ?_
    rw [Finset.prod_ne_zero_iff]
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
    have hg : Nat.gcd d (p - 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ hg)
  set X : ℕ := n * q * M with hX
  have hX1 : 1 ≤ X := by
    have : 1 ≤ n * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 1 ≤ n * q := this
      _ ≤ n * q * M := Nat.le_mul_of_pos_right _ hM1
  have hnqX : n * q ≤ X := Nat.le_mul_of_pos_right _ hM1
  -- natural-number bound R on samples and size
  have hXK : X ^ K ≤ X ^ P := Nat.pow_le_pow_right hX1 (by omega)
  have hXP1 : 1 ≤ X ^ P := Nat.one_le_pow _ _ hX1
  have hXXP : X ≤ X ^ P := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ P := Nat.pow_le_pow_right hX1 (by omega)
  set R : ℕ := D * (3 * (t + 1)) ^ D * X ^ (P * D) with hR
  have hbase1 : 1 ≤ 3 * (t + 1) * X ^ P := by
    have : 1 ≤ 3 * (t + 1) := by omega
    calc 1 = 1 * 1 := rfl
      _ ≤ 3 * (t + 1) * X ^ P := Nat.mul_le_mul this hXP1
  have hsR : F.samples n q t ≤ R := by
    calc F.samples n q t ≤ K₂ * (t + 1) * F₀.samples n q 0 := hs
      _ ≤ D * (3 * (t + 1)) * X ^ P := by
        apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (hs₀.trans hXK)
      _ ≤ D * (3 * (t + 1)) ^ D * X ^ (P * D) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_
        · calc 3 * (t + 1) = (3 * (t + 1)) ^ 1 := (pow_one _).symm
            _ ≤ (3 * (t + 1)) ^ D := Nat.pow_le_pow_right (by omega) hD1
        · calc X ^ P = X ^ (P * 1) := by rw [mul_one]
            _ ≤ X ^ (P * D) := Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left _ hD1)
  have hzR : F.size n q t ≤ R := by
    calc F.size n q t ≤ K₂ * ((t + 1) * (F₀.size n q 0 + n * q + 1)) ^ K₂ := hz
      _ ≤ D * ((t + 1) * (3 * X ^ P)) ^ D := by
        apply Nat.mul_le_mul (by omega)
        calc ((t + 1) * (F₀.size n q 0 + n * q + 1)) ^ K₂
            ≤ ((t + 1) * (3 * X ^ P)) ^ K₂ := by
              apply Nat.pow_le_pow_left
              apply Nat.mul_le_mul_left
              have h1 := hz₀.trans hXK
              have h2 := hnqX.trans hXXP
              omega
          _ ≤ ((t + 1) * (3 * X ^ P)) ^ D := by
              apply Nat.pow_le_pow_right _ (by omega)
              have : 1 ≤ (t + 1) * (3 * X ^ P) := by
                calc 1 = 1 * 1 := rfl
                  _ ≤ (t + 1) * (3 * X ^ P) := Nat.mul_le_mul (by omega) (by omega)
              omega
      _ = D * (3 * (t + 1)) ^ D * X ^ (P * D) := by
        rw [show (t + 1) * (3 * X ^ P) = 3 * (t + 1) * X ^ P by ring, mul_pow, ← pow_mul]
        ring
  -- real-number bound on R
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB2r : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hα0 : 0 ≤ (B : ℝ) ^ (1 + c) * Real.log q := by
    have := hlog2.le.trans hlogq; positivity
  have hβ1 : 1 ≤ (B : ℝ) ^ (2 + c) * Real.log q := by
    have h4 : (4 : ℝ) ≤ (B : ℝ) ^ (2 + c) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (B : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hB2r (by norm_num)
        _ ≤ (B : ℝ) ^ (2 + c) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hl : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith
  have hXY : (X : ℝ) ≤ (n : ℝ) ^ (C₀ * ((B : ℝ) ^ (1 + c) * Real.log q)) *
      (B : ℝ) ^ (C₀ * ((B : ℝ) ^ (2 + c) * Real.log q)) := by
    have h := hCn
    rw [mul_assoc C₀, mul_assoc C₀] at h
    exact_mod_cast h
  have hfinal := final_ineq (n : ℝ) (B : ℝ) Lg (X : ℝ) ((B : ℝ) ^ (1 + c) * Real.log q)
    ((B : ℝ) ^ (2 + c) * Real.log q) C₀ E D P t hn1 hB2r hLg1 htLg (by positivity) hXY hα0 hβ1
    hC₀ hE hD1
  have hRcast : (R : ℝ) = (D : ℝ) * (3 * ((t : ℝ) + 1)) ^ D * (X : ℝ) ^ (P * D) := by
    simp [hR]
  rw [← hRcast] at hfinal
  simp only [mul_assoc] at hfinal ⊢
  -- conclude
  refine ⟨fun s => ?_, ?_, ?_⟩
  · have h := himp hsucc₀ s
    have hhalf := half_pow_ceil_logb_le ε hε0
    linarith
  · calc (F.samples n q t : ℝ) ≤ R := by exact_mod_cast hsR
      _ ≤ _ := hfinal
  · calc (F.size n q t : ℝ) ≤ R := by exact_mod_cast hzR
      _ ≤ _ := hfinal
