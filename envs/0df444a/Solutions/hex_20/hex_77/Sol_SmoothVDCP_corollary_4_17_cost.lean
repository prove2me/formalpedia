-- Prove2me | solution 1 for SmoothVDCP.corollary_4_17_cost
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T23:35:09.004724+00:00
-- url     : https://prove2.me/submissions/14475a9a-d358-4241-9896-a6294c4138c5

import Mathlib
import Definitions.hex_9a.hex_53.Def_SmoothVDCP_Circuits
import Theorems.hex_06.hex_38.Thm_SmoothVDCP_lemma_3_11

open SmoothVDCP

/-- The per-prime factor appearing in the cost bound. -/
def cost417F (n p : ℕ) : ℕ :=
  8 * p * (n + 1) * ∏ d ∈ Finset.Ico 2 p,
    ((n + 1) ^ (Nat.gcd d (p - 1) * Nat.clog 2 (Nat.gcd d (p - 1) + 1)) *
      Nat.gcd d (p - 1) ^ (Nat.gcd d (p - 1) * (Nat.gcd d (p - 1) - 1) / 2 *
        Nat.clog 2 (Nat.gcd d (p - 1) + 1)))

lemma cost417_gsum_le (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Nat.gcd d N ≤ N * N.divisors.card := by
  calc ∑ d ∈ Finset.Ioc 0 N, Nat.gcd d N
      ≤ ∑ d ∈ Finset.Ioc 0 N, ∑ g ∈ N.divisors, if g ∣ d then g else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        rw [← Finset.sum_filter]
        apply Finset.single_le_sum (f := fun g => g) (fun _ _ => Nat.zero_le _)
        rw [Finset.mem_filter, Nat.mem_divisors]
        simp only [Finset.mem_Ioc] at hd
        exact ⟨⟨Nat.gcd_dvd_right d N, by omega⟩, Nat.gcd_dvd_left d N⟩
    _ = ∑ g ∈ N.divisors, ∑ d ∈ Finset.Ioc 0 N, if g ∣ d then g else 0 := Finset.sum_comm
    _ = ∑ g ∈ N.divisors, (N / g) * g := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ g ∈ N.divisors, N := Finset.sum_le_sum (fun g _ => Nat.div_mul_le_self N g)
    _ = N * N.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma cost417_gsum_Ico_le (p : ℕ) (hp : 2 ≤ p) :
    ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) ≤ (p - 1) * (p - 1).divisors.card := by
  refine le_trans (Finset.sum_le_sum_of_subset ?_) (cost417_gsum_le (p - 1))
  intro d hd
  simp only [Finset.mem_Ico, Finset.mem_Ioc] at hd ⊢
  omega

lemma cost417_F_le_nat (n p : ℕ) (hn : 1 ≤ n) (hp : 2 ≤ p) :
    cost417F n p ≤ n ^ (1 + Nat.clog 2 p * ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1)) *
      p ^ (5 + Nat.clog 2 p * ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1)
        + p * (Nat.clog 2 p * ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1))) := by
  unfold cost417F
  set κ := Nat.clog 2 p with hκ
  set S := ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) with hS
  have hprod : ∏ d ∈ Finset.Ico 2 p,
      ((n + 1) ^ (Nat.gcd d (p - 1) * Nat.clog 2 (Nat.gcd d (p - 1) + 1)) *
        Nat.gcd d (p - 1) ^ (Nat.gcd d (p - 1) * (Nat.gcd d (p - 1) - 1) / 2 *
          Nat.clog 2 (Nat.gcd d (p - 1) + 1)))
      ≤ (n + 1) ^ (κ * S) * p ^ (p * (κ * S)) := by
    calc _ ≤ ∏ d ∈ Finset.Ico 2 p,
          ((n + 1) ^ (Nat.gcd d (p - 1) * κ) * p ^ (Nat.gcd d (p - 1) * (p * κ))) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro d hd
          have hd' := Finset.mem_Ico.mp hd
          have hg1 : Nat.gcd d (p - 1) ≤ p - 1 :=
            Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d (p - 1))
          set g := Nat.gcd d (p - 1) with hg
          have hκg : Nat.clog 2 (g + 1) ≤ κ := Nat.clog_mono_right 2 (by omega)
          apply Nat.mul_le_mul
          · exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left g hκg)
          · calc g ^ (g * (g - 1) / 2 * Nat.clog 2 (g + 1))
                  ≤ p ^ (g * (g - 1) / 2 * Nat.clog 2 (g + 1)) :=
                  Nat.pow_le_pow_left (by omega) _
              _ ≤ p ^ (g * (p * κ)) := by
                  apply Nat.pow_le_pow_right (by omega)
                  have h1 : g * (g - 1) / 2 ≤ g * p :=
                    le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left g (by omega))
                  calc g * (g - 1) / 2 * Nat.clog 2 (g + 1) ≤ (g * p) * κ := Nat.mul_le_mul h1 hκg
                    _ = g * (p * κ) := by ring
      _ = (n + 1) ^ (κ * S) * p ^ (p * (κ * S)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
            ← Finset.sum_mul, ← Finset.sum_mul, ← hS]
          ring
  have h1 : n + 1 ≤ n * p := by nlinarith
  have h8 : 8 * p ≤ p ^ 4 := by
    have : 8 ≤ p ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    calc 8 * p ≤ p ^ 3 * p := Nat.mul_le_mul_right p this
      _ = p ^ 4 := by ring
  calc 8 * p * (n + 1) * _
      ≤ p ^ 4 * (n * p) * ((n * p) ^ (κ * S) * p ^ (p * (κ * S))) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul h8 h1)
        exact le_trans hprod (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _))
    _ = _ := by ring

lemma cost417_clog_bound (c : ℝ) (hc : 0 < c) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ m : ℕ, 2 ≤ m → (Nat.clog 2 m : ℝ) ≤ C2 * (m : ℝ) ^ c := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 1 / (c * Real.log 2), by positivity, ?_⟩
  intro m hm
  have hm0 : (0:ℝ) < m := by
    have : (0:ℕ) < m := by omega
    exact_mod_cast this
  have hm1 : (1:ℝ) ≤ (m:ℝ) ^ c :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) hc.le
  have hk := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := m) (by omega)
  have hkpos := Nat.clog_pos (b := 2) (n := m) (by norm_num) (by omega)
  rw [Nat.pred_eq_sub_one] at hk
  set k := Nat.clog 2 m
  have hk' : ((2:ℝ)) ^ (k - 1) < m := by exact_mod_cast hk
  have hlog : ((k:ℝ) - 1) * Real.log 2 < Real.log m := by
    have := Real.log_lt_log (by positivity) hk'
    rw [Real.log_pow] at this
    have hcast : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at this
    exact this
  have hle := Real.log_le_rpow_div (x := m) hm0.le hc
  have h3 : ((k:ℝ) - 1) * Real.log 2 < (m:ℝ) ^ c / c := lt_of_lt_of_le hlog hle
  have h4 : (k:ℝ) - 1 < (m:ℝ) ^ c / c / Real.log 2 := (lt_div_iff₀ hl).mpr h3
  have h5 : (1 + 1 / (c * Real.log 2)) * (m:ℝ) ^ c = (m:ℝ) ^ c + (m:ℝ) ^ c / c / Real.log 2 := by
    field_simp
  rw [h5]
  linarith

lemma cost417_K_bound (c C1 C2 : ℝ) (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (h1 : ∀ N : ℕ, 1 ≤ N → ((Nat.divisors N).card : ℝ) ≤ C1 * (N : ℝ) ^ (c / 2))
    (h2 : ∀ m : ℕ, 2 ≤ m → (Nat.clog 2 m : ℝ) ≤ C2 * (m : ℝ) ^ (c / 2))
    (p : ℕ) (hp : 2 ≤ p) :
    ((Nat.clog 2 p * ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) : ℕ) : ℝ)
      ≤ (C1 * C2) * (p : ℝ) ^ (1 + c) := by
  have hp0 : (0:ℝ) < p := by
    have : (0:ℕ) < p := by omega
    exact_mod_cast this
  have hS := cost417_gsum_Ico_le p hp
  have hτ := h1 (p - 1) (by omega)
  have hκ := h2 p hp
  have hp1 : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hp1' : (0:ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : ((p - 1 : ℕ) : ℝ) ^ (c / 2) ≤ (p:ℝ) ^ (c / 2) :=
    Real.rpow_le_rpow hp1' hp1 (by linarith)
  have hSr : ((∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) : ℕ) : ℝ)
      ≤ p * (C1 * (p:ℝ) ^ (c / 2)) := by
    calc ((∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) : ℕ) : ℝ)
        ≤ (((p - 1) * (p - 1).divisors.card : ℕ) : ℝ) := by exact_mod_cast hS
      _ = ((p - 1 : ℕ) : ℝ) * ((p - 1).divisors.card : ℝ) := Nat.cast_mul _ _
      _ ≤ p * (C1 * (p:ℝ) ^ (c / 2)) :=
          mul_le_mul hp1 (le_trans hτ (mul_le_mul_of_nonneg_left hpow hC1))
            (Nat.cast_nonneg _) hp0.le
  have hsplit : (p:ℝ) ^ (1 + c) = (p:ℝ) ^ (c / 2) * p * (p:ℝ) ^ (c / 2) := by
    rw [show (1 + c) = (c / 2 + 1) + c / 2 by ring, Real.rpow_add hp0, Real.rpow_add hp0,
      Real.rpow_one]
  rw [Nat.cast_mul, hsplit]
  calc (Nat.clog 2 p : ℝ) * _
      ≤ (C2 * (p:ℝ) ^ (c / 2)) * (p * (C1 * (p:ℝ) ^ (c / 2))) :=
        mul_le_mul hκ hSr (Nat.cast_nonneg _) (mul_nonneg hC2 (Real.rpow_nonneg hp0.le _))
    _ = _ := by ring

lemma cost417_F_le_real (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D) (n p B : ℕ) (hn : 1 ≤ n)
    (hp : 2 ≤ p) (hpB : p ≤ B)
    (hK : ((Nat.clog 2 p * ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) : ℕ) : ℝ)
      ≤ D * (p : ℝ) ^ (1 + c)) :
    (cost417F n p : ℝ) ≤
      (n : ℝ) ^ ((2 * D + 6) * (B : ℝ) ^ (1 + c)) * (B : ℝ) ^ ((2 * D + 6) * (B : ℝ) ^ (2 + c)) := by
  have hnat := cost417_F_le_nat n p hn hp
  set K := Nat.clog 2 p * ∑ d ∈ Finset.Ico 2 p, Nat.gcd d (p - 1) with hKdef
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0:ℝ) < p := by linarith
  have hpB' : (p:ℝ) ≤ B := by exact_mod_cast hpB
  have hA1 : (1:ℝ) ≤ (p:ℝ) ^ (1 + c) := Real.one_le_rpow hp1 (by linarith)
  have hA2 : (p:ℝ) ^ (1 + c) ≤ (p:ℝ) ^ (2 + c) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hpp : (p:ℝ) * (p:ℝ) ^ (1 + c) = (p:ℝ) ^ (2 + c) := by
    rw [show (2 + c) = 1 + (1 + c) by ring, Real.rpow_add hp0 1 (1 + c), Real.rpow_one]
  have hB1 : (p:ℝ) ^ (1 + c) ≤ (B:ℝ) ^ (1 + c) := Real.rpow_le_rpow hp0.le hpB' (by linarith)
  have hB2 : (p:ℝ) ^ (2 + c) ≤ (B:ℝ) ^ (2 + c) := Real.rpow_le_rpow hp0.le hpB' (by linarith)
  have hKr : (0:ℝ) ≤ (K:ℝ) := Nat.cast_nonneg _
  have hDB1 : D * (p:ℝ) ^ (1 + c) ≤ D * (B:ℝ) ^ (1 + c) := mul_le_mul_of_nonneg_left hB1 hD
  have hDB2 : D * (p:ℝ) ^ (2 + c) ≤ D * (B:ℝ) ^ (2 + c) := mul_le_mul_of_nonneg_left hB2 hD
  have hDA : D * (p:ℝ) ^ (1 + c) ≤ D * (p:ℝ) ^ (2 + c) := mul_le_mul_of_nonneg_left hA2 hD
  have hpK : (p:ℝ) * K ≤ D * (p:ℝ) ^ (2 + c) := by
    rw [← hpp]
    calc (p:ℝ) * K ≤ p * (D * (p:ℝ) ^ (1 + c)) := mul_le_mul_of_nonneg_left hK hp0.le
      _ = D * (p * (p:ℝ) ^ (1 + c)) := by ring
  have hDBnn : 0 ≤ D * (B:ℝ) ^ (2 + c) := le_trans (mul_nonneg hD (by linarith)) hDB2
  have e1 : (((1 + K : ℕ)) : ℝ) ≤ (2 * D + 6) * (B:ℝ) ^ (1 + c) := by
    push_cast
    nlinarith
  have e2 : (((5 + K + p * K : ℕ)) : ℝ) ≤ (2 * D + 6) * (B:ℝ) ^ (2 + c) := by
    push_cast
    nlinarith
  calc (cost417F n p : ℝ) ≤ ((n ^ (1 + K) * p ^ (5 + K + p * K) : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = (n:ℝ) ^ (((1 + K : ℕ)) : ℝ) * (p:ℝ) ^ (((5 + K + p * K : ℕ)) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]; push_cast; ring
    _ ≤ (n:ℝ) ^ ((2 * D + 6) * (B:ℝ) ^ (1 + c)) * (B:ℝ) ^ ((2 * D + 6) * (B:ℝ) ^ (2 + c)) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le hn1 e1
        · calc (p:ℝ) ^ (((5 + K + p * K : ℕ)) : ℝ) ≤ (B:ℝ) ^ (((5 + K + p * K : ℕ)) : ℝ) :=
                Real.rpow_le_rpow hp0.le hpB' (Nat.cast_nonneg _)
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_trans hp1 hpB') e2
        · positivity
        · positivity

theorem solution :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (n q B : ℕ), 1 ≤ n → 1 < q → IsSmooth B q →
        let M : ℕ := ∏ p ∈ q.primeFactors,
            (8 * p * (n + 1) * ∏ d ∈ Finset.Ico 2 p,
              ((n + 1) ^ (Nat.gcd d (p - 1) * Nat.clog 2 (Nat.gcd d (p - 1) + 1)) *
                Nat.gcd d (p - 1) ^ (Nat.gcd d (p - 1) * (Nat.gcd d (p - 1) - 1) / 2 *
                  Nat.clog 2 (Nat.gcd d (p - 1) + 1)))) ^ q.factorization p
        ((n * q * M : ℕ) : ℝ) ≤
          (n : ℝ) ^ (C * (B : ℝ) ^ (1 + c) * Real.log q) *
            (B : ℝ) ^ (C * (B : ℝ) ^ (2 + c) * Real.log q) := by
  intro c hc
  obtain ⟨C1, hC1⟩ := SmoothVDCP.lemma_3_11 (c / 2) (by linarith)
  obtain ⟨C2, hC2nn, hC2⟩ := cost417_clog_bound (c / 2) (by linarith)
  have hC1nn : 0 ≤ C1 := by
    have := hC1 1 le_rfl
    simp at this
    linarith
  have hDnn : 0 ≤ C1 * C2 := mul_nonneg hC1nn hC2nn
  set D := C1 * C2 with hD
  set A := 2 * D + 6 with hA
  have hA0 : 0 ≤ A := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + A) / Real.log 2, div_pos (by linarith) hl, ?_⟩
  intro n q B hn hq hB M
  have hM : M = ∏ p ∈ q.primeFactors, cost417F n p ^ q.factorization p := rfl
  have hq0 : q ≠ 0 := by omega
  have hpf : ∀ p ∈ q.primeFactors, 2 ≤ p ∧ p ≤ B := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp.two_le, hB p hpp (Nat.dvd_of_mem_primeFactors hp)⟩
  have hB2 : 2 ≤ B := by
    have hmf := Nat.minFac_prime (by omega : q ≠ 1)
    exact le_trans hmf.two_le (hB _ hmf (Nat.minFac_dvd q))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0:ℝ) < B := by linarith
  set X : ℝ := (n:ℝ) ^ (A * (B:ℝ) ^ (1 + c)) * (B:ℝ) ^ (A * (B:ℝ) ^ (2 + c)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hFX : ∀ p ∈ q.primeFactors, (cost417F n p : ℝ) ≤ X := by
    intro p hp
    obtain ⟨hp2, hpB⟩ := hpf p hp
    exact cost417_F_le_real c D hc hDnn n p B hn hp2 hpB
      (cost417_K_bound c C1 C2 hc hC1nn hC2nn hC1 hC2 p hp2)
  set Ω := ∑ p ∈ q.primeFactors, q.factorization p with hΩ
  have hMX : (M : ℝ) ≤ X ^ Ω := by
    rw [hM, Nat.cast_prod, hΩ, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hFX p hp) _
  have hqB : (q:ℝ) ≤ (B:ℝ) ^ Ω := by
    have : q ≤ B ^ Ω := by
      calc q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
            Nat.prod_primeFactors_pow_factorization hq0
        _ ≤ ∏ p ∈ q.primeFactors, B ^ q.factorization p :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
              (fun p hp => Nat.pow_le_pow_left (hpf p hp).2 _)
        _ = B ^ Ω := by rw [Finset.prod_pow_eq_pow_sum]
    exact_mod_cast this
  have h2q : (2:ℝ) ^ Ω ≤ q := by
    have : 2 ^ Ω ≤ q := by
      calc 2 ^ Ω = ∏ p ∈ q.primeFactors, 2 ^ q.factorization p := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
              (fun p hp => Nat.pow_le_pow_left (hpf p hp).1 _)
        _ = q := (Nat.prod_primeFactors_pow_factorization hq0).symm
    exact_mod_cast this
  have hq1 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq1
  set L := Real.log q / Real.log 2 with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hl]; linarith
  have hΩL : (Ω:ℝ) ≤ L := by
    rw [hL, le_div_iff₀ hl]
    have := Real.log_le_log (by positivity) h2q
    rwa [Real.log_pow] at this
  have hΩ0 : (0:ℝ) ≤ Ω := Nat.cast_nonneg _
  have hb1 : (1:ℝ) ≤ (B:ℝ) ^ (1 + c) := Real.one_le_rpow hB1 (by linarith)
  have hb2 : (1:ℝ) ≤ (B:ℝ) ^ (2 + c) := Real.one_le_rpow hB1 (by linarith)
  have hXΩ : X ^ Ω = (n:ℝ) ^ (A * (B:ℝ) ^ (1 + c) * Ω) * (B:ℝ) ^ (A * (B:ℝ) ^ (2 + c) * Ω) := by
    rw [hX, mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul_natCast hB0.le]
  have hcast : ((n * q * M : ℕ) : ℝ) = (n:ℝ) * q * M := by push_cast; ring
  rw [hcast]
  calc (n:ℝ) * q * M ≤ (n:ℝ) * (B:ℝ) ^ Ω * X ^ Ω :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqB hn0.le) hMX (Nat.cast_nonneg _)
          (mul_nonneg hn0.le (pow_nonneg hB0.le _))
    _ = (n:ℝ) ^ (1 + A * (B:ℝ) ^ (1 + c) * Ω) *
          (B:ℝ) ^ ((Ω:ℝ) + A * (B:ℝ) ^ (2 + c) * Ω) := by
        rw [hXΩ, Real.rpow_add hn0 1 (A * (B:ℝ) ^ (1 + c) * Ω), Real.rpow_add hB0 (Ω:ℝ) (A * (B:ℝ) ^ (2 + c) * Ω), Real.rpow_one, Real.rpow_natCast]; ring
    _ ≤ _ := by
        have e1 : (1 + A) / Real.log 2 * (B:ℝ) ^ (1 + c) * Real.log q
            = (1 + A) * (B:ℝ) ^ (1 + c) * L := by rw [hL]; ring
        have e2 : (1 + A) / Real.log 2 * (B:ℝ) ^ (2 + c) * Real.log q
            = (1 + A) * (B:ℝ) ^ (2 + c) * L := by rw [hL]; ring
        rw [e1, e2]
        apply mul_le_mul
        · apply Real.rpow_le_rpow_of_exponent_le hn1
          nlinarith [mul_nonneg (mul_nonneg hA0 (by linarith : (0:ℝ) ≤ (B:ℝ) ^ (1 + c)))
            (sub_nonneg.mpr hΩL), mul_nonneg (sub_nonneg.mpr hb1) (by linarith : (0:ℝ) ≤ L)]
        · apply Real.rpow_le_rpow_of_exponent_le hB1
          nlinarith [mul_nonneg (mul_nonneg hA0 (by linarith : (0:ℝ) ≤ (B:ℝ) ^ (2 + c)))
            (sub_nonneg.mpr hΩL), mul_nonneg (sub_nonneg.mpr hb2) (by linarith : (0:ℝ) ≤ L)]
        · positivity
        · positivity
