-- Prove2me | solution 2 for Helfgott.sum_log_sq_primes_le_book2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T13:38:19.688372+00:00
-- url     : https://prove2.me/submissions/3130281d-9cf6-4e5a-aaf9-b9707eedf49a

import Mathlib
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
import Theorems.hex_3f.hex_a7.Thm_TaoFivePrimes_schoenfeld_psi_error_large

open Real Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

lemma logsq_psi_sub (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) = ∑ n ∈ Ioc a b, (Λ n : ℝ) := by
  have h1 : Chebyshev.psi (b : ℝ) = ∑ n ∈ Ioc 0 b, (Λ n : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
  have h2 : Chebyshev.psi (a : ℝ) = ∑ n ∈ Ioc 0 a, (Λ n : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
  have hd : Disjoint (Ioc 0 a) (Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ioc] at hx hx'
    omega
  have hu : Ioc 0 a ∪ Ioc a b = Ioc 0 b := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hsum : (∑ n ∈ Ioc 0 b, (Λ n : ℝ))
      = (∑ n ∈ Ioc 0 a, (Λ n : ℝ)) + ∑ n ∈ Ioc a b, (Λ n : ℝ) := by
    rw [← Finset.sum_union hd, hu]
  rw [h1, h2, hsum]
  ring

set_option maxHeartbeats 1000000 in
theorem solution {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y := by
  have hy0 : 0 < y := by linarith
  set N : ℕ := ⌊y⌋₊ with hNdef
  set N2 : ℕ := ⌊y / 2⌋₊ with hN2def
  set Z : ℕ := ⌊3 * y / 4⌋₊ with hZdef
  set L : ℝ := Real.log y with hLdef
  have hNle : (N : ℝ) ≤ y := by rw [hNdef]; exact Nat.floor_le (by linarith)
  have hNge : y - 1 ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one y
    rw [← hNdef] at h
    linarith
  have hN2le : (N2 : ℝ) ≤ y / 2 := by rw [hN2def]; exact Nat.floor_le (by linarith)
  have hN2ge : y / 2 - 1 ≤ (N2 : ℝ) := by
    have h := Nat.lt_floor_add_one (y / 2)
    rw [← hN2def] at h
    linarith
  have hZle : (Z : ℝ) ≤ 3 * y / 4 := by rw [hZdef]; exact Nat.floor_le (by linarith)
  have hZge : 3 * y / 4 - 1 ≤ (Z : ℝ) := by
    have h := Nat.lt_floor_add_one (3 * y / 4)
    rw [← hZdef] at h
    linarith
  have hN2N : N2 ≤ N := by rw [hN2def, hNdef]; exact Nat.floor_le_floor (by linarith)
  have hZN : Z ≤ N := by rw [hZdef, hNdef]; exact Nat.floor_le_floor (by linarith)
  have hN2Z : N2 ≤ Z := by rw [hN2def, hZdef]; exact Nat.floor_le_floor (by linarith)
  have hL0 : 0 ≤ L := by rw [hLdef]; exact Real.log_nonneg (by linarith)
  have hL4 : (1 / 4 : ℝ) ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hy0]
    have h1 : Real.exp (1 / 4) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hlog34 : Real.log (3 / 4) ≤ -(1 / 4 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    have h2 : Real.log (3 / 4) = - Real.log (4 / 3) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    have h3 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
      have h4 : (1 / 4 : ℝ) = 1 - (4 / 3)⁻¹ := by norm_num
      linarith
    rw [h2]
    linarith
  -- pointwise bound on the summand
  have hpt : ∀ p ∈ (Ioc N2 N).filter Nat.Prime,
      Real.log p ^ 2 ≤ L * Real.log p - (1 / 4) * (if p ≤ Z then Real.log p else 0) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hpI
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hlpL : Real.log p ≤ L := by
      rw [hLdef]
      exact Real.log_le_log hp0 (le_trans (by exact_mod_cast hp2) hNle)
    by_cases hpZ : p ≤ Z
    · rw [if_pos hpZ]
      have hpz : (p : ℝ) ≤ 3 * y / 4 := le_trans (by exact_mod_cast hpZ) hZle
      have hlp_le : Real.log p ≤ L - 1 / 4 := by
        have h1 : Real.log p ≤ Real.log (3 * y / 4) := Real.log_le_log hp0 hpz
        have h2 : Real.log (3 * y / 4) = L + Real.log (3 / 4) := by
          rw [show (3 * y / 4 : ℝ) = y * (3 / 4) by ring,
            Real.log_mul (by linarith) (by norm_num), hLdef]
        linarith
      calc Real.log p ^ 2 = Real.log p * Real.log p := sq (Real.log p)
        _ ≤ Real.log p * (L - 1 / 4) := mul_le_mul_of_nonneg_left hlp_le hlp0
        _ = L * Real.log p - 1 / 4 * Real.log p := by ring
    · rw [if_neg hpZ, mul_zero, sub_zero]
      calc Real.log p ^ 2 = Real.log p * Real.log p := sq (Real.log p)
        _ ≤ Real.log p * L := mul_le_mul_of_nonneg_left hlpL hlp0
        _ = L * Real.log p := by ring
  set Atot : ℝ := ∑ p ∈ (Ioc N2 N).filter Nat.Prime, Real.log p with hAtotdef
  set A : ℝ := ∑ p ∈ (Ioc N2 N).filter Nat.Prime,
    (if p ≤ Z then Real.log p else 0) with hAdef
  have hSbound : ∑ p ∈ (Ioc N2 N).filter Nat.Prime, Real.log p ^ 2
      ≤ L * Atot - (1 / 4) * A := by
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [hAtotdef, hAdef, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hAeq : A = ∑ p ∈ (Ioc N2 Z).filter Nat.Prime, Real.log p := by
    rw [hAdef, ← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hle⟩
      exact ⟨⟨h1, hle⟩, hpr⟩
    · rintro ⟨⟨h1, hle⟩, hpr⟩
      exact ⟨⟨⟨h1, le_trans hle hZN⟩, hpr⟩, hle⟩
  have hAtot_if : Atot = ∑ n ∈ Ioc N2 N, (if n.Prime then Real.log n else 0) := by
    rw [hAtotdef, Finset.sum_filter]
  have hA_if : A = ∑ n ∈ Ioc N2 Z, (if n.Prime then Real.log n else 0) := by
    rw [hAeq, Finset.sum_filter]
  have hAtot_bound : Atot ≤ Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ) := by
    rw [logsq_psi_sub N2 N hN2N, hAtot_if]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h : n.Prime
    · rw [if_pos h, ArithmeticFunction.vonMangoldt_apply_prime h]
    · rw [if_neg h]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hA_bound : A ≤ Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ) := by
    rw [logsq_psi_sub N2 Z hN2Z, hA_if]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h : n.Prime
    · rw [if_pos h, ArithmeticFunction.vonMangoldt_apply_prime h]
    · rw [if_neg h]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hPQ : (Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ)) - A
      ≤ (Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ)) - Atot := by
    rw [logsq_psi_sub N2 Z hN2Z, logsq_psi_sub N2 N hN2N, hA_if, hAtot_if]
    have e1 : ∑ n ∈ Ioc N2 Z, (Λ n : ℝ)
          - ∑ n ∈ Ioc N2 Z, (if n.Prime then Real.log n else 0)
        = ∑ n ∈ Ioc N2 Z, (if n.Prime then 0 else (Λ n : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n.Prime
      · rw [if_pos h, if_pos h, ArithmeticFunction.vonMangoldt_apply_prime h]; ring
      · rw [if_neg h, if_neg h]; ring
    have e2 : ∑ n ∈ Ioc N2 N, (Λ n : ℝ)
          - ∑ n ∈ Ioc N2 N, (if n.Prime then Real.log n else 0)
        = ∑ n ∈ Ioc N2 N, (if n.Prime then 0 else (Λ n : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n.Prime
      · rw [if_pos h, if_pos h, ArithmeticFunction.vonMangoldt_apply_prime h]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [e1, e2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x hx
      simp only [Finset.mem_Ioc] at hx ⊢
      exact ⟨hx.1, le_trans hx.2 hZN⟩
    · intro x _ _
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
  have hPQ_nonneg : (1 / 4 : ℝ) * ((Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ)) - A)
      ≤ L * ((Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ)) - Atot) := by
    have hQ0 : 0 ≤ (Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ)) - A :=
      sub_nonneg.mpr hA_bound
    have hP0 : 0 ≤ (Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ)) - Atot :=
      sub_nonneg.mpr hAtot_bound
    nlinarith [hPQ, hQ0, hP0, hL4]
  have hS2 : ∑ p ∈ (Ioc N2 N).filter Nat.Prime, Real.log p ^ 2
      ≤ L * (Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ))
        - (1 / 4) * (Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ)) := by
    have e : L * (Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ))
        - (1 / 4) * (Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ))
        = (L * Atot - (1 / 4) * A)
          + (L * ((Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ)) - Atot)
            - (1 / 4) * ((Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ)) - A)) := by ring
    rw [e]
    linarith [hSbound, hPQ_nonneg]
  -- the two psi error bounds
  have hdelta : ∀ t : ℝ, y / 2 - 1 ≤ t → t ≤ y →
      L * |Chebyshev.psi t - t| ≤ 0.04 * t ∧ |Chebyshev.psi t - t| ≤ 0.004 * t := by
    intro t ht1 ht2
    have htpos : 0 < t := by linarith
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
    by_cases hbig : t ≤ 10 ^ 10
    · have hcert : |Chebyshev.psi t - t| ≤ (4 / 5 : ℝ) * Real.sqrt t :=
        Helfgott.psi_cert_gap t (by linarith) hbig
      have hy_le : y ≤ 2 * 10 ^ 10 + 2 := by linarith
      have hL24 : L ≤ 24 := by
        rw [hLdef, Real.log_le_iff_le_exp hy0]
        have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h4 : (2 * 10 ^ 10 + 2 : ℝ) ≤ (2.7 : ℝ) ^ 24 := by norm_num
        calc y ≤ 2 * 10 ^ 10 + 2 := hy_le
          _ ≤ (2.7 : ℝ) ^ 24 := h4
          _ ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h27 24
          _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
      have hs1 : (480 : ℝ) ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 480)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hs2 : (200 : ℝ) ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hst0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      constructor
      · calc L * |Chebyshev.psi t - t| ≤ L * ((4 / 5) * Real.sqrt t) :=
              mul_le_mul_of_nonneg_left hcert hL0
          _ ≤ 24 * ((4 / 5) * Real.sqrt t) := by
              apply mul_le_mul_of_nonneg_right hL24
              positivity
          _ ≤ 0.04 * t := by
              have hb : (19.2 : ℝ) ≤ 0.04 * Real.sqrt t := by linarith [hs1]
              have e1 : 24 * ((4 / 5) * Real.sqrt t) = 19.2 * Real.sqrt t := by ring
              rw [e1]
              calc 19.2 * Real.sqrt t ≤ (0.04 * Real.sqrt t) * Real.sqrt t :=
                    mul_le_mul_of_nonneg_right hb hst0
                _ = 0.04 * t := by rw [mul_assoc, hsq]
      · calc |Chebyshev.psi t - t| ≤ (4 / 5) * Real.sqrt t := hcert
          _ ≤ 0.004 * t := by
              have hb : (0.8 : ℝ) ≤ 0.004 * Real.sqrt t := by linarith [hs2]
              have e1 : (4 / 5) * Real.sqrt t = 0.8 * Real.sqrt t := by norm_num
              rw [e1]
              calc 0.8 * Real.sqrt t ≤ (0.004 * Real.sqrt t) * Real.sqrt t :=
                    mul_le_mul_of_nonneg_right hb hst0
                _ = 0.004 * t := by rw [mul_assoc, hsq]
    · push_neg at hbig
      have hsch := TaoFivePrimes.schoenfeld_psi_error_large t (by linarith)
      have hlogt7 : (7 : ℝ) ≤ Real.log t := by
        rw [Real.le_log_iff_exp_le htpos]
        have h1 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ 7 ≤ (2.72 : ℝ) ^ 7 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) 7
        have h3 : (2.72 : ℝ) ^ 7 ≤ 10 ^ 10 := by norm_num
        linarith
      have hlogtpos : 0 < Real.log t := by linarith
      have hlog3 : Real.log 3 ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hy3t : y ≤ 3 * t := by linarith
      have hLle : L ≤ 1.6 * Real.log t := by
        have h1 : Real.log y ≤ Real.log (3 * t) := Real.log_le_log hy0 hy3t
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        rw [hLdef]
        linarith
      constructor
      · calc L * |Chebyshev.psi t - t| ≤ L * (t / (40 * Real.log t)) :=
              mul_le_mul_of_nonneg_left hsch hL0
          _ ≤ (1.6 * Real.log t) * (t / (40 * Real.log t)) := by
              apply mul_le_mul_of_nonneg_right hLle
              exact div_nonneg htpos.le (by positivity)
          _ = 0.04 * t := by
              field_simp
              ring
      · calc |Chebyshev.psi t - t| ≤ t / (40 * Real.log t) := hsch
          _ ≤ 0.004 * t := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [hlogt7, htpos]
  have hdN : L * |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤ 0.04 * (N : ℝ) ∧
      |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤ 0.004 * (N : ℝ) :=
    hdelta (N : ℝ) (by linarith) hNle
  have hdN2 : L * |Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)| ≤ 0.04 * (N2 : ℝ) ∧
      |Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)| ≤ 0.004 * (N2 : ℝ) :=
    hdelta (N2 : ℝ) (by linarith) (by linarith [hN2le])
  have hdZ : L * |Chebyshev.psi (Z : ℝ) - (Z : ℝ)| ≤ 0.04 * (Z : ℝ) ∧
      |Chebyshev.psi (Z : ℝ) - (Z : ℝ)| ≤ 0.004 * (Z : ℝ) :=
    hdelta (Z : ℝ) (by linarith) (by linarith [hZle])
  have hup : L * (Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ))
      ≤ L * ((N : ℝ) - N2) + 0.04 * (N : ℝ) + 0.04 * (N2 : ℝ) := by
    have e : Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ)
        = ((N : ℝ) - N2) + (Chebyshev.psi (N : ℝ) - (N : ℝ))
          - (Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)) := by ring
    rw [e]
    have h1 : L * (Chebyshev.psi (N : ℝ) - (N : ℝ))
        ≤ L * |Chebyshev.psi (N : ℝ) - (N : ℝ)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hL0
    have h2 : L * (-(Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)))
        ≤ L * |Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) hL0
    linarith [hdN.1, hdN2.1, h1, h2]
  have hZlow : (1 / 4 : ℝ) * (Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ))
      ≥ (1 / 4 : ℝ) * ((Z : ℝ) - N2 - 0.004 * (Z : ℝ) - 0.004 * (N2 : ℝ)) := by
    have e : Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ)
        = ((Z : ℝ) - N2) + (Chebyshev.psi (Z : ℝ) - (Z : ℝ))
          - (Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)) := by ring
    have a1 : -(0.004 * (Z : ℝ)) ≤ Chebyshev.psi (Z : ℝ) - (Z : ℝ) := (abs_le.mp hdZ.2).1
    have a2 : -(0.004 * (N2 : ℝ)) ≤ -(Chebyshev.psi (N2 : ℝ) - (N2 : ℝ)) :=
      neg_le_neg (abs_le.mp hdN2.2).2
    have hsum : ((Z : ℝ) - N2) - 0.004 * (Z : ℝ) - 0.004 * (N2 : ℝ)
        ≤ Chebyshev.psi (Z : ℝ) - Chebyshev.psi (N2 : ℝ) := by
      rw [e]
      linarith only [a1, a2]
    linarith only [hsum]
  have hLy : L + 1 / 4 ≤ 0.00125 * y := by
    have hlog2000 : Real.log 2000 ≤ 8 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : (2.7 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
      have h3 : (2000 : ℝ) ≤ (2.7 : ℝ) ^ 8 := by norm_num
      have h1 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hsplit : Real.log y = Real.log (y / 2000) + Real.log 2000 := by
      have h2 : (y / 2000) * 2000 = y := by field_simp
      calc Real.log y = Real.log ((y / 2000) * 2000) := by rw [h2]
        _ = Real.log (y / 2000) + Real.log 2000 := by
              rw [Real.log_mul (by positivity) (by norm_num)]
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < y / 2000 by linarith)
    have : L ≤ y / 2000 + 7 := by
      rw [hLdef, hsplit]
      linarith
    linarith
  have hfinal : ∑ p ∈ (Ioc N2 N).filter Nat.Prime, Real.log p ^ 2
      ≤ L * (y / 2 + 1) + 0.06 * y - (1 / 4) * (y / 4 - 1 - 0.005 * y) := by
    have hb1 : L * (Chebyshev.psi (N : ℝ) - Chebyshev.psi (N2 : ℝ)) ≤ L * (y / 2 + 1) + 0.06 * y := by
      have h1 : L * ((N : ℝ) - N2) ≤ L * (y / 2 + 1) := by
        apply mul_le_mul_of_nonneg_left _ hL0
        linarith [hNle, hN2ge]
      have h2 : 0.04 * (N : ℝ) + 0.04 * (N2 : ℝ) ≤ 0.06 * y := by
        linarith [hNle, hN2le]
      linarith [hup, h1, h2]
    have hb2 : (1 / 4 : ℝ) * ((Z : ℝ) - N2 - 0.004 * (Z : ℝ) - 0.004 * (N2 : ℝ))
        ≥ (1 / 4 : ℝ) * (y / 4 - 1 - 0.005 * y) := by
      have : (Z : ℝ) - N2 - 0.004 * (Z : ℝ) - 0.004 * (N2 : ℝ) ≥ y / 4 - 1 - 0.005 * y := by
        linarith [hZge, hZle, hN2le, hN2ge]
      linarith
    linarith [hS2, hZlow, hb1, hb2]
  calc ∑ p ∈ (Ioc N2 N).filter Nat.Prime, Real.log p ^ 2
      ≤ L * (y / 2 + 1) + 0.06 * y - (1 / 4) * (y / 4 - 1 - 0.005 * y) := hfinal
    _ = 1 / 2 * y * L + (L - 0.00125 * y + 0.25) := by ring
    _ ≤ 1 / 2 * y * L := by linarith [hLy]
    _ = 1 / 2 * y * Real.log y := by rw [hLdef]

