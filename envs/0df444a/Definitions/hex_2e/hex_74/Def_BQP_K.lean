-- Prove2me | Definitions.hex_2e.hex_74.Def_BQP_K
-- name    : BQP_K
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:54:00.229057+00:00
-- url     : https://prove2.me/theorems/2e74ab21-ab51-51e8-b748-02766ee32322
-- title:
--   Asymptotic assembly of the running time
-- statement:
--   Asymptotic assembly of the running time.
--
--   If a quantity $X$ is bounded by a polynomial in $N,k,L$ plus a polynomial times $(N+d)^d(N+1)^n$ with $n\le C_4k(\log_2N+\log_2k+1)$ and $d=n(5k+1)$, where $k=\lceil1/\eta\rceil$, $\eta\in(0,1]$, $N\ge2$, then there are constants $C,a,b$ (independent of the instance and $\eta$) with
--   $$X\le C\,2^{a\eta^{-2}\log_2^2(N/\eta)}(L+1)^b .$$
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Mathlib
section

open scoped BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP
namespace K

theorem le_two_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

theorem succ_le_two_pow_log (x s : ℕ) (hs : Nat.log 2 x + 1 ≤ s) : x + 1 ≤ 2 ^ s := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
  exact le_trans h (Nat.pow_le_pow_right (by norm_num) hs)

theorem exp_bound (e₁ e₂ e₃ C₄ c₀ k s n : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hn : n ≤ C₄ * k * s) :
    (s + 3) * e₁ + (16 * s * e₂ + 2 * s * e₃ + (c₀ + 3 * s) * (n * (5 * k + 1)) + s * n) ≤
      (4 * e₁ + 16 * e₂ + 2 * e₃ + 6 * C₄ * (c₀ + 3) + C₄) * (k * s) ^ 2 := by
  have hq : s ≤ (k * s) ^ 2 := by
    have : s ≤ k * s := Nat.le_mul_of_pos_left s hk
    nlinarith
  have hd : n * (5 * k + 1) ≤ 6 * C₄ * k * k * s := by
    calc n * (5 * k + 1) ≤ (C₄ * k * s) * (6 * k) := Nat.mul_le_mul hn (by omega)
      _ = 6 * C₄ * k * k * s := by ring
  have h1 : (s + 3) * e₁ ≤ 4 * e₁ * (k * s) ^ 2 := by
    have : s + 3 ≤ 4 * s := by omega
    calc (s + 3) * e₁ ≤ 4 * s * e₁ := Nat.mul_le_mul_right _ this
      _ ≤ 4 * (k * s) ^ 2 * e₁ := by gcongr
      _ = 4 * e₁ * (k * s) ^ 2 := by ring
  have h2 : 16 * s * e₂ ≤ 16 * e₂ * (k * s) ^ 2 := by
    calc 16 * s * e₂ ≤ 16 * (k * s) ^ 2 * e₂ := by gcongr
      _ = _ := by ring
  have h3 : 2 * s * e₃ ≤ 2 * e₃ * (k * s) ^ 2 := by
    calc 2 * s * e₃ ≤ 2 * (k * s) ^ 2 * e₃ := by gcongr
      _ = _ := by ring
  have h4 : (c₀ + 3 * s) * (n * (5 * k + 1)) ≤ 6 * C₄ * (c₀ + 3) * (k * s) ^ 2 := by
    have : c₀ + 3 * s ≤ (c₀ + 3) * s := by nlinarith
    calc (c₀ + 3 * s) * (n * (5 * k + 1)) ≤ ((c₀ + 3) * s) * (6 * C₄ * k * k * s) :=
          Nat.mul_le_mul this hd
      _ = 6 * C₄ * (c₀ + 3) * (k * s) ^ 2 := by ring
  have h5 : s * n ≤ C₄ * (k * s) ^ 2 := by
    calc s * n ≤ s * (C₄ * k * s) := Nat.mul_le_mul_left _ hn
      _ ≤ s * (C₄ * k * s) * k := Nat.le_mul_of_pos_right _ hk
      _ = C₄ * (k * s) ^ 2 := by ring
  nlinarith

theorem nat_core (C₁ e₁ C₂ e₂ C₃ e₃ C₄ : ℕ) (N m L k n : ℕ) (hN : 1 ≤ N) (hm : m < N)
    (hk : 1 ≤ k) (hn : n ≤ C₄ * k * (Nat.log 2 N + Nat.log 2 k + 1)) :
    C₁ * (N + m + k + L + 2) ^ e₁ +
          2 ^ 40 * (C₂ * ((N + 1) * (k + 1) * (L + 1)) ^ e₂ + 1) ^ 8 *
            (C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + n * (5 * k + 1)) ^ (n * (5 * k + 1)) *
              (N + 1) ^ n + 1) ≤ (C₁ + 2 ^ 40 * (C₂ + 1) ^ 8 * (C₃ + 1)) *
        2 ^ ((4 * e₁ + 16 * e₂ + 2 * e₃ + 6 * C₄ * (1 + 6 * C₄ + 3) + C₄) *
          (k * (Nat.log 2 N + Nat.log 2 k + 2)) ^ 2) * (L + 1) ^ (e₁ + 8 * e₂) := by
  set s := Nat.log 2 N + Nat.log 2 k + 2 with hsdef
  set c₀ := 1 + 6 * C₄ with hc₀
  set d := n * (5 * k + 1) with hddef
  have hs1 : 1 ≤ s := by omega
  have hN1 : N + 1 ≤ 2 ^ s := succ_le_two_pow_log N s (by omega)
  have hk1 : k + 1 ≤ 2 ^ s := succ_le_two_pow_log k s (by omega)
  have hsP : s ≤ 2 ^ s := le_two_pow s
  have hn' : n ≤ C₄ * k * s := le_trans hn (Nat.mul_le_mul_left _ (by omega))
  have hP1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hL1 : 1 ≤ L + 1 := by omega

  have hT1 : N + m + k + L + 2 ≤ 2 ^ (s + 3) * (L + 1) := by
    rw [pow_add]; norm_num
    nlinarith
  have hT1' : (N + m + k + L + 2) ^ e₁ ≤ 2 ^ ((s + 3) * e₁) * (L + 1) ^ e₁ := by
    calc (N + m + k + L + 2) ^ e₁ ≤ (2 ^ (s + 3) * (L + 1)) ^ e₁ := Nat.pow_le_pow_left hT1 _
      _ = _ := by rw [mul_pow, ← pow_mul]

  have hNK : (N + 1) * (k + 1) ≤ 2 ^ (2 * s) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hN1 hk1
  have hT2 : C₂ * ((N + 1) * (k + 1) * (L + 1)) ^ e₂ + 1 ≤
      (C₂ + 1) * (2 ^ (2 * s * e₂) * (L + 1) ^ e₂) := by
    have hY : ((N + 1) * (k + 1) * (L + 1)) ^ e₂ ≤ 2 ^ (2 * s * e₂) * (L + 1) ^ e₂ := by
      calc ((N + 1) * (k + 1) * (L + 1)) ^ e₂ ≤ (2 ^ (2 * s) * (L + 1)) ^ e₂ :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hNK) _
        _ = _ := by rw [mul_pow, ← pow_mul]
    have h1 : 1 ≤ 2 ^ (2 * s * e₂) * (L + 1) ^ e₂ :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hT2' : (C₂ * ((N + 1) * (k + 1) * (L + 1)) ^ e₂ + 1) ^ 8 ≤
      (C₂ + 1) ^ 8 * (2 ^ (16 * s * e₂) * (L + 1) ^ (8 * e₂)) := by
    calc _ ≤ ((C₂ + 1) * (2 ^ (2 * s * e₂) * (L + 1) ^ e₂)) ^ 8 := Nat.pow_le_pow_left hT2 _
      _ = _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        congr 3 <;> ring

  have hNd : N + d ≤ 2 ^ (c₀ + 3 * s) := by
    have hd : d ≤ 6 * C₄ * k * k * s := by
      calc d ≤ (C₄ * k * s) * (6 * k) := Nat.mul_le_mul hn' (by omega)
        _ = 6 * C₄ * k * k * s := by ring
    have hk' : k ≤ 2 ^ s := by omega
    have hkks : k * k * s ≤ 2 ^ (3 * s) := by
      rw [show 3 * s = s + s + s by ring, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul hk' hk') hsP
    have hc : 1 + 6 * C₄ ≤ 2 ^ c₀ := le_two_pow _
    have hN' : N ≤ 2 ^ (3 * s) := by
      have : 2 ^ s ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [pow_add]
    have h3 : 1 ≤ 2 ^ (3 * s) := Nat.one_le_two_pow
    calc N + d ≤ 2 ^ (3 * s) + 6 * C₄ * 2 ^ (3 * s) := by
          have : 6 * C₄ * k * k * s = 6 * C₄ * (k * k * s) := by ring
          have h6 : 6 * C₄ * (k * k * s) ≤ 6 * C₄ * 2 ^ (3 * s) := Nat.mul_le_mul_left _ hkks
          omega
      _ = (1 + 6 * C₄) * 2 ^ (3 * s) := by ring
      _ ≤ 2 ^ c₀ * 2 ^ (3 * s) := Nat.mul_le_mul_right _ hc
  have hT3 : C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + d) ^ d * (N + 1) ^ n + 1 ≤
      (C₃ + 1) * 2 ^ (2 * s * e₃ + (c₀ + 3 * s) * d + s * n) := by
    have hA : ((N + 1) * (k + 1)) ^ e₃ ≤ 2 ^ (2 * s * e₃) := by
      calc ((N + 1) * (k + 1)) ^ e₃ ≤ (2 ^ (2 * s)) ^ e₃ := Nat.pow_le_pow_left hNK _
        _ = _ := by rw [← pow_mul]
    have hB : (N + d) ^ d ≤ 2 ^ ((c₀ + 3 * s) * d) := by
      calc (N + d) ^ d ≤ (2 ^ (c₀ + 3 * s)) ^ d := Nat.pow_le_pow_left hNd _
        _ = _ := by rw [← pow_mul]
    have hC : (N + 1) ^ n ≤ 2 ^ (s * n) := by
      calc (N + 1) ^ n ≤ (2 ^ s) ^ n := Nat.pow_le_pow_left hN1 _
        _ = _ := by rw [← pow_mul]
    have hprod : C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + d) ^ d * (N + 1) ^ n ≤
        C₃ * 2 ^ (2 * s * e₃ + (c₀ + 3 * s) * d + s * n) := by
      calc C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + d) ^ d * (N + 1) ^ n
          = C₃ * ((((N + 1) * (k + 1)) ^ e₃ * (N + d) ^ d) * (N + 1) ^ n) := by ring
        _ ≤ C₃ * ((2 ^ (2 * s * e₃) * 2 ^ ((c₀ + 3 * s) * d)) * 2 ^ (s * n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC)
        _ = _ := by rw [← pow_add, ← pow_add]
    have h1 : 1 ≤ 2 ^ (2 * s * e₃ + (c₀ + 3 * s) * d + s * n) := Nat.one_le_two_pow
    nlinarith

  set G := (4 * e₁ + 16 * e₂ + 2 * e₃ + 6 * C₄ * (c₀ + 3) + C₄) * (k * s) ^ 2 with hG
  have hE := exp_bound e₁ e₂ e₃ C₄ c₀ k s n hk hs1 hn'
  rw [← hddef, ← hG] at hE
  have hE1 : (s + 3) * e₁ ≤ G := by rw [hG]; omega
  have hE2 : 16 * s * e₂ + (2 * s * e₃ + (c₀ + 3 * s) * d + s * n) ≤ G := by rw [hG]; omega
  have hLa : (L + 1) ^ e₁ ≤ (L + 1) ^ (e₁ + 8 * e₂) := Nat.pow_le_pow_right hL1 (by omega)
  have hLb : (L + 1) ^ (8 * e₂) ≤ (L + 1) ^ (e₁ + 8 * e₂) := Nat.pow_le_pow_right hL1 (by omega)
  have hW1 : 2 ^ ((s + 3) * e₁) ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) hE1
  have hW2 : 2 ^ (16 * s * e₂) * 2 ^ (2 * s * e₃ + (c₀ + 3 * s) * d + s * n) ≤ 2 ^ G := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hE2
  have hterm1 : C₁ * (N + m + k + L + 2) ^ e₁ ≤ C₁ * (2 ^ G * (L + 1) ^ (e₁ + 8 * e₂)) := by
    gcongr
    exact le_trans hT1' (Nat.mul_le_mul hW1 hLa)
  have hterm2 : 2 ^ 40 * (C₂ * ((N + 1) * (k + 1) * (L + 1)) ^ e₂ + 1) ^ 8 *
      (C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + d) ^ d * (N + 1) ^ n + 1) ≤
      2 ^ 40 * (C₂ + 1) ^ 8 * (C₃ + 1) * (2 ^ G * (L + 1) ^ (e₁ + 8 * e₂)) := by
    calc _ ≤ 2 ^ 40 * ((C₂ + 1) ^ 8 * (2 ^ (16 * s * e₂) * (L + 1) ^ (8 * e₂))) *
          ((C₃ + 1) * 2 ^ (2 * s * e₃ + (c₀ + 3 * s) * d + s * n)) := by
          gcongr
      _ = 2 ^ 40 * (C₂ + 1) ^ 8 * (C₃ + 1) *
          ((2 ^ (16 * s * e₂) * 2 ^ (2 * s * e₃ + (c₀ + 3 * s) * d + s * n)) *
            (L + 1) ^ (8 * e₂)) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ C₁ * (2 ^ G * (L + 1) ^ (e₁ + 8 * e₂)) +
        2 ^ 40 * (C₂ + 1) ^ 8 * (C₃ + 1) * (2 ^ G * (L + 1) ^ (e₁ + 8 * e₂)) :=
        Nat.add_le_add hterm1 hterm2
    _ = _ := by ring

theorem real_est (N k : ℕ) (η : ℝ) (hN : 2 ≤ N) (hη : 0 < η) (hη1 : η ≤ 1)
    (hk : k = ⌈1 / η⌉₊) (hk1 : 1 ≤ k) :
    ((k : ℝ) * ((Nat.log 2 N + Nat.log 2 k + 2 : ℕ) : ℝ)) ^ 2 ≤
      64 * ((η⁻¹) ^ 2 * (Real.logb 2 (N / η)) ^ 2) := by
  set s := Nat.log 2 N + Nat.log 2 k + 2 with hs
  set ℓ := Real.logb 2 (N / η) with hℓ
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNη : (2 : ℝ) ≤ N / η := by
    rw [le_div_iff₀ hη]; linarith
  have hℓ1 : 1 ≤ ℓ := by
    have : Real.logb 2 2 ≤ Real.logb 2 (N / η) :=
      (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hNη
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hkR : (k : ℝ) ≤ 2 / η := by
    have h1 : (k : ℝ) < 1 / η + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    have : 2 / η = 1 / η + 1 / η := by ring
    linarith
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hsR : (s : ℝ) ≤ 4 * ℓ := by
    have hlN : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
      have := Real.natLog_le_logb N 2; exact_mod_cast this
    have hlk : (Nat.log 2 k : ℝ) ≤ Real.logb 2 k := by
      have := Real.natLog_le_logb k 2; exact_mod_cast this
    have hlk2 : Real.logb 2 k ≤ Real.logb 2 (2 / η) :=
      (Real.logb_le_logb (by norm_num) (by linarith) (by positivity)).mpr hkR
    have h2η : Real.logb 2 (2 / η) = 1 - Real.logb 2 η := by
      rw [Real.logb_div (by norm_num) hη.ne', Real.logb_self_eq_one (by norm_num)]
    have hNη' : ℓ = Real.logb 2 N - Real.logb 2 η := by
      rw [hℓ, Real.logb_div (by linarith) hη.ne']
    have : (s : ℝ) = (Nat.log 2 N : ℝ) + (Nat.log 2 k : ℝ) + 2 := by rw [hs]; push_cast; ring
    rw [this]; linarith
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hks : ((k : ℝ) * s) ^ 2 ≤ 64 * ((η⁻¹) ^ 2 * ℓ ^ 2) := by
    have h1 : (k : ℝ) * s ≤ 2 / η * (4 * ℓ) :=
      mul_le_mul hkR hsR hs0 (by positivity)
    have h2 : (0 : ℝ) ≤ (k : ℝ) * s := by positivity
    have h3 : (2 / η * (4 * ℓ)) ^ 2 = 64 * ((η⁻¹) ^ 2 * ℓ ^ 2) := by
      field_simp; ring
    calc ((k : ℝ) * s) ^ 2 ≤ (2 / η * (4 * ℓ)) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = _ := h3
  exact hks

end K

open K in
theorem asym (C₁ e₁ C₂ e₂ C₃ e₃ C₄ : ℕ) :
    ∃ (C a : ℝ) (b : ℕ), 0 < C ∧ 0 < a ∧
      ∀ (N m L k n X : ℕ) (η : ℝ), 2 ≤ N → m < N → 0 < η → η ≤ 1 → k = ⌈1 / η⌉₊ →
        n ≤ C₄ * k * (Nat.log 2 N + Nat.log 2 k + 1) →
        X ≤ C₁ * (N + m + k + L + 2) ^ e₁ +
          2 ^ 40 * (C₂ * ((N + 1) * (k + 1) * (L + 1)) ^ e₂ + 1) ^ 8 *
            (C₃ * ((N + 1) * (k + 1)) ^ e₃ * (N + n * (5 * k + 1)) ^ (n * (5 * k + 1)) *
              (N + 1) ^ n + 1) →
        (X : ℝ) ≤ C * (2 : ℝ) ^ (a * (η⁻¹) ^ 2 * (Real.logb 2 (N / η)) ^ 2) *
          ((L : ℝ) + 1) ^ b := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 4 * e₁ + 16 * e₂ + 2 * e₃ + 6 * C₄ * (1 + 6 * C₄ + 3) + C₄ :=
    ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = C₁ + 2 ^ 40 * (C₂ + 1) ^ 8 * (C₃ + 1) := ⟨_, rfl⟩
  refine ⟨(K₀ : ℝ) + 1, 64 * ((c : ℝ) + 1), e₁ + 8 * e₂, by positivity, by positivity, ?_⟩
  intro N m L k n X η hN hm hη hη1 hk hn hX
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.one_le_ceil_iff]; positivity
  have hcore := le_trans hX (nat_core C₁ e₁ C₂ e₂ C₃ e₃ C₄ N m L k n (by omega) hm hk1 hn)
  rw [← hc, ← hK₀] at hcore
  clear hX hc hK₀
  set s := Nat.log 2 N + Nat.log 2 k + 2 with hs
  have hcoreR : (X : ℝ) ≤ (K₀ : ℝ) * (2 : ℝ) ^ ((c * (k * s) ^ 2 : ℕ) : ℝ) *
      ((L : ℝ) + 1) ^ (e₁ + 8 * e₂) := by
    rw [Real.rpow_natCast]; exact_mod_cast hcore
  clear hcore hn
  have hks := real_est N k η hN hη hη1 hk hk1
  rw [← hs] at hks
  set ℓ := Real.logb 2 (N / η) with hℓ
  have hexp : ((c * (k * s) ^ 2 : ℕ) : ℝ) ≤ 64 * ((c : ℝ) + 1) * (η⁻¹) ^ 2 * ℓ ^ 2 := by
    push_cast
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hq : (0 : ℝ) ≤ (η⁻¹) ^ 2 * ℓ ^ 2 := by positivity
    calc (c : ℝ) * ((k : ℝ) * s) ^ 2 ≤ c * (64 * ((η⁻¹) ^ 2 * ℓ ^ 2)) :=
          mul_le_mul_of_nonneg_left hks hc0
      _ ≤ ((c : ℝ) + 1) * (64 * ((η⁻¹) ^ 2 * ℓ ^ 2)) := by nlinarith
      _ = _ := by ring
  have hpow : (2 : ℝ) ^ ((c * (k * s) ^ 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (64 * ((c : ℝ) + 1) * (η⁻¹) ^ 2 * ℓ ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hL0 : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ (e₁ + 8 * e₂) := by positivity
  calc (X : ℝ) ≤ _ := hcoreR
    _ ≤ ((K₀ : ℝ) + 1) * (2 : ℝ) ^ (64 * ((c : ℝ) + 1) * (η⁻¹) ^ 2 * ℓ ^ 2) *
        ((L : ℝ) + 1) ^ (e₁ + 8 * e₂) := by
      gcongr
      · linarith

end QP
end BernoulliQPTAS.Scheduling

end


