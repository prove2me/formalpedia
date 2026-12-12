-- Prove2me | Definitions.hex_dd.hex_90.Def_V2T64l_NonprimeMid
-- name    : V2T64l_NonprimeMid
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T08:38:15.554777+00:00
-- url     : https://prove2.me/theorems/dd90face-30e5-5246-9dc9-e28e336654eb
-- title:
--   V2T64l_NonprimeMid
-- statement:
--   Analytic part of psi-theta < 1.4262 sqrt N for 10^6 <= N < 10^12.

import Mathlib
import Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
import Definitions.hex_ea.hex_c9.Def_V2T45_PsiSmall
import Definitions.hex_c4.hex_0d.Def_V2T46b_PsiTable
import Definitions.hex_6e.hex_ec.Def_V2T60b_SmallPsiTableMain
import Definitions.hex_bd.hex_79.Def_V2T62_SmallPsi700

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Prelim
/-- `ψ(n)` for natural `n`. -/
noncomputable def psiN (n : ℕ) : ℝ := ∑ m ∈ Icc 1 n, (Λ m : ℝ)

theorem psiN_succ (n : ℕ) : psiN (n + 1) = psiN n + Λ (n + 1) := by
  rw [psiN, sum_Icc_succ_top (by omega), psiN]

/-- `θ(n) = ∑_{p ≤ n} log p`. -/
noncomputable def thetaN (n : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p

theorem psiN_eq (n : ℕ) :
    psiN n = thetaN n + ∑ m ∈ Icc 1 n, (if m.Prime then 0 else (Λ m : ℝ)) := by
  rw [psiN, thetaN, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h]; ring
  · ring

theorem thetaN_le_psiN (n : ℕ) : thetaN n ≤ psiN n := by
  rw [psiN_eq]
  have : 0 ≤ ∑ m ∈ Icc 1 n, (if m.Prime then 0 else (Λ m : ℝ)) :=
    sum_nonneg fun m _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  linarith



/-- `θ(n) + (ψ(n) − θ(n)) = ψ(n)` for the sieve table's `thS`, `ppS`. -/
theorem thS_add_ppS (n : ℕ) : SmallTab.thS n + SmallTab.ppS n = ∑ m ∈ Icc 1 n, (Λ m : ℝ) := by
  unfold SmallTab.thS SmallTab.ppS
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h]; ring
  · ring

/-- `|ψ(n) − n| ≤ √n` for `12 ≤ n < 10⁶`, from the kernel-checked table `SmallTab.small_table`. -/
theorem psi_two_sided_small {n : ℕ} (h1 : 12 ≤ n) (h2 : (n : ℝ) < 1000000) :
    |∑ m ∈ Icc 1 n, (Λ m : ℝ) - n| ≤ √(n : ℝ) := by
  obtain ⟨r1, r2, -, -⟩ := SmallTab.small_table (t := (n : ℝ)) (by exact_mod_cast h1) h2
  rw [Nat.floor_natCast, thS_add_ppS] at r1 r2
  rw [abs_le]; constructor <;> linarith

/-- `ψ(n) ≤ 1.03883 n` for `n < 10⁶`. -/
theorem psiN_le_1e6 (n : ℕ) (h : (n : ℝ) < 1000000) : psiN n ≤ 1.03883 * n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [psiN]
  rcases le_or_gt n 700 with h7 | h7
  · exact (Small.psi_lt_small_700 hpos h7).le
  · have h1 : 12 ≤ n := by omega
    have hb := psi_two_sided_small h1 h
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0
    have hs : (26 : ℝ) ≤ √(n : ℝ) := by
      have h676 : (676 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 676 ≤ n)
      exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hsq0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hA : 0 ≤ √(n : ℝ) * (√(n : ℝ) - 26) := mul_nonneg hsq0 (by linarith)
    have hC : √(n : ℝ) ≤ n / 26 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [hA, hss]
    have hD : (n : ℝ) / 26 ≤ 0.03883 * n := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [hn0]
    unfold psiN
    have h2 := (abs_le.1 hb).2
    linarith

/-- `N^{1/3} < 10⁶` for `N < 10¹²`. -/
theorem rpow_third_lt {N : ℕ} (h : (N : ℝ) < 10 ^ 12) : (N : ℝ) ^ ((1 / 3 : ℝ)) < 1000000 := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : (N : ℝ) < ((10000 : ℝ) ^ 3) := by
    have h12 : ((10000 : ℝ) ^ 3) = 10 ^ 12 := by norm_num
    rw [h12]; exact h
  have h3 : ((10000 : ℝ) ^ 3) ^ ((1 / 3 : ℝ)) = 10000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 := Real.rpow_lt_rpow hN0 h1 (by norm_num : (0 : ℝ) < 1 / 3)
  rw [h3] at h2; linarith

/-- `N^{1/4} < 10⁶` for `N < 10¹²`. -/
theorem rpow_quarter_lt {N : ℕ} (h : (N : ℝ) < 10 ^ 12) : (N : ℝ) ^ ((1 / 4 : ℝ)) < 1000000 := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : (N : ℝ) < ((10000 : ℝ) ^ 4) := by
    have h16 : ((10000 : ℝ) ^ 4) = 10 ^ 16 := by norm_num
    rw [h16]; linarith
  have h3 : ((10000 : ℝ) ^ 4) ^ ((1 / 4 : ℝ)) = 10000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 := Real.rpow_lt_rpow hN0 h1 (by norm_num : (0 : ℝ) < 1 / 4)
  rw [h3] at h2; linarith


/-- Pointwise domination of the non-prime prime powers. -/
theorem nonprime_term_le (N m : ℕ) (hm : m ∈ Icc 1 N) :
    (if m.Prime then 0 else (Λ m : ℝ)) ≤
      ∑ p ∈ (Icc 1 (Nat.sqrt N)).filter Nat.Prime, ∑ k ∈ Icc 2 (Nat.log p N),
        (if m = p ^ k then Real.log p else 0) := by
  have hnonneg : ∀ p ∈ (Icc 1 (Nat.sqrt N)).filter Nat.Prime, ∀ k ∈ Icc 2 (Nat.log p N),
      0 ≤ (if m = p ^ k then Real.log p else 0) := by
    intro p hp k _
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (mem_filter.1 hp).2.one_lt.le)
    · exact le_rfl
  split_ifs with hprime
  · exact sum_nonneg fun p hp => sum_nonneg fun k hk => hnonneg p hp k hk
  by_cases hpp : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra h; have : k = 1 := by omega
      subst this; exact hprime (by simpa using hp)
    have hmN := (mem_Icc.1 hm).2
    have hpsq : p ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := hmN
    have hkL : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hmN
    have hΛ : (Λ (p ^ k) : ℝ) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hΛ]
    have hpmem : p ∈ (Icc 1 (Nat.sqrt N)).filter Nat.Prime :=
      mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, hpsq⟩, hp⟩
    refine le_trans ?_ (single_le_sum (fun p hp => sum_nonneg fun k hk => hnonneg p hp k hk) hpmem)
    refine le_trans ?_ (single_le_sum (fun k hk => hnonneg p hpmem k hk) (mem_Icc.2 ⟨hk2, hkL⟩))
    simp
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]
    exact sum_nonneg fun p hp => sum_nonneg fun k hk => hnonneg p hp k hk

/-- `ψ(N) − θ(N) ≤ ψ(√N) + N^{1/3} log N`. -/
theorem nonprime_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, (if m.Prime then 0 else (Λ m : ℝ)) ≤
      psiN (Nat.sqrt N) + (N : ℝ) ^ ((1 / 3) : ℝ) * Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set P := (Icc 1 (Nat.sqrt N)).filter Nat.Prime with hP
  refine (sum_le_sum fun m hm => nonprime_term_le N m hm).trans ?_
  rw [sum_comm]
  -- swap and count
  have hcount : ∀ p ∈ P, ∑ m ∈ Icc 1 N, ∑ k ∈ Icc 2 (Nat.log p N),
      (if m = p ^ k then Real.log p else 0) ≤
      Real.log p + (if p ^ 3 ≤ N then Real.log N else 0) := by
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [sum_comm]
    have h1 : ∑ k ∈ Icc 2 (Nat.log p N), ∑ m ∈ Icc 1 N, (if m = p ^ k then Real.log p else 0) ≤
        ∑ k ∈ Icc 2 (Nat.log p N), Real.log p := by
      refine sum_le_sum fun k _ => ?_
      rw [sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hlp]
    refine h1.trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    set L := Nat.log p N
    have hpL : p ^ L ≤ N := Nat.pow_log_le_self p (by omega)
    have hLlog : (L : ℝ) * Real.log p ≤ Real.log N := by
      have hp0 : (0 : ℝ) < (p : ℝ) ^ L := pow_pos (by exact_mod_cast hpp.pos) L
      rw [← Real.log_pow]; exact Real.log_le_log hp0 (by exact_mod_cast hpL)
    split_ifs with h3
    · rcases le_or_gt L 1 with hL | hL
      · rw [show L + 1 - 2 = 0 by omega, Nat.cast_zero, zero_mul]
        have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
        linarith
      · rw [Nat.cast_sub (by omega)]; push_cast
        nlinarith
    · have hL : L ≤ 2 := by
        by_contra h; push Not at h
        exact h3 (le_trans (Nat.pow_le_pow_right hpp.pos h) hpL)
      have : ((L + 1 - 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : L + 1 - 2 ≤ 1)
      nlinarith
  refine (sum_le_sum hcount).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · -- primes up to `√N`
    simp only [hP, psiN]
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split_ifs with h
    · rw [ArithmeticFunction.vonMangoldt_apply_prime h]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  · -- primes with `p³ ≤ N`: at most `N^{1/3}` of them
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hN))
    have hsub : P.filter (fun p => p ^ 3 ≤ N) ⊆ Icc 1 ⌊(N : ℝ) ^ ((1 / 3) : ℝ)⌋₊ := by
      intro p hp
      simp only [hP, mem_filter, mem_Icc] at hp ⊢
      refine ⟨hp.1.1.1, Nat.le_floor ?_⟩
      have h3 : ((p : ℝ) ^ (3 : ℕ)) ≤ N := by exact_mod_cast hp.2
      calc (p : ℝ) = ((p : ℝ) ^ (3 : ℕ)) ^ ((1 / 3) : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (N : ℝ) ^ ((1 / 3) : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    calc ((P.filter (fun p => p ^ 3 ≤ N)).card : ℝ) ≤ (Icc 1 ⌊(N : ℝ) ^ ((1 / 3) : ℝ)⌋₊).card := by
          exact_mod_cast card_le_card hsub
      _ = ⌊(N : ℝ) ^ ((1 / 3) : ℝ)⌋₊ := by simp
      _ ≤ (N : ℝ) ^ ((1 / 3) : ℝ) := Nat.floor_le (by positivity)


/-- `N^{1/3} log N ≤ 6 √N`. -/
theorem cbrt_log_le {N : ℝ} (hN : 0 ≤ N) : N ^ ((1 / 3 : ℝ)) * Real.log N ≤ 6 * √N := by
  have h := Real.log_le_rpow_div hN (by norm_num : (0 : ℝ) < 1 / 6)
  have h3 : 0 ≤ N ^ ((1 / 3 : ℝ)) := Real.rpow_nonneg hN _
  calc N ^ ((1 / 3 : ℝ)) * Real.log N ≤ N ^ ((1 / 3 : ℝ)) * (N ^ ((1 / 6 : ℝ)) / (1 / 6)) :=
        mul_le_mul_of_nonneg_left h h3
    _ = 6 * (N ^ ((1 / 3 : ℝ)) * N ^ ((1 / 6 : ℝ))) := by ring
    _ = 6 * √N := by
        rw [← Real.rpow_add' hN (by norm_num), Real.sqrt_eq_rpow]; norm_num

/-- `√N ≤ N / a` when `a² ≤ N`. -/
theorem sqrt_le_div {N a : ℝ} (ha : 0 < a) (h : a ^ 2 ≤ N) : √N ≤ N / a := by
  have hs : a ≤ √N := Real.le_sqrt_of_sq_le h
  have hN : 0 ≤ N := le_trans (sq_nonneg a) h
  rw [le_div_iff₀ ha]
  calc √N * a ≤ √N * √N := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = N := Real.mul_self_sqrt hN

/-- `c ≤ log N` from `exp c ≤ N`, for `c = k` a natural number, via `e < 2.7182818286`. -/
theorem nat_le_log {N : ℝ} {k : ℕ} (h : (2.7182818286 : ℝ) ^ k ≤ N) : (k : ℝ) ≤ Real.log N := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity) h
  rw [Real.le_log_iff_exp_le hN]
  calc Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (2.7182818286 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k
    _ ≤ N := h

/-- `x / log³ x ≤ x / k³` when `log x ≥ k`. -/
theorem div_log_cube_le {x : ℝ} {k : ℝ} (hx : 0 ≤ x) (hk : 0 < k) (h : k ≤ Real.log x) :
    x / Real.log x ^ 3 ≤ x / k ^ 3 :=
  div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_left₀ hk.le h 3)

theorem log_ge_23 {x : ℝ} (hx : 10 ^ 10 ≤ x) : 23 ≤ Real.log x := by
  have := nat_le_log (N := x) (k := 23) (by norm_num; linarith)
  exact_mod_cast this


theorem nonprime_sum_le4 (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, (if m.Prime then 0 else (Λ m : ℝ)) ≤
      thetaN (Nat.sqrt N) + thetaN ⌊(N : ℝ) ^ ((1 / 3) : ℝ)⌋₊ + thetaN ⌊(N : ℝ) ^ ((1 / 4) : ℝ)⌋₊ +
        (N : ℝ) ^ ((1 / 5) : ℝ) * Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set P := (Icc 1 (Nat.sqrt N)).filter Nat.Prime with hP
  refine (sum_le_sum fun m hm => nonprime_term_le N m hm).trans ?_
  rw [sum_comm]
  have hcount : ∀ p ∈ P, ∑ m ∈ Icc 1 N, ∑ k ∈ Icc 2 (Nat.log p N),
      (if m = p ^ k then Real.log p else 0) ≤
      Real.log p + (if p ^ 3 ≤ N then Real.log p else 0) + (if p ^ 4 ≤ N then Real.log p else 0) +
        (if p ^ 5 ≤ N then Real.log N else 0) := by
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [sum_comm]
    have h1 : ∑ k ∈ Icc 2 (Nat.log p N), ∑ m ∈ Icc 1 N, (if m = p ^ k then Real.log p else 0) ≤
        ∑ k ∈ Icc 2 (Nat.log p N), Real.log p := by
      refine sum_le_sum fun k _ => ?_
      rw [sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hlp]
    refine h1.trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    set L := Nat.log p N
    have hpL : p ^ L ≤ N := Nat.pow_log_le_self p (by omega)
    have hLlog : (L : ℝ) * Real.log p ≤ Real.log N := by
      have hp0 : (0 : ℝ) < (p : ℝ) ^ L := pow_pos (by exact_mod_cast hpp.pos) L
      rw [← Real.log_pow]; exact Real.log_le_log hp0 (by exact_mod_cast hpL)
    have hle : ∀ j, j ≤ L → p ^ j ≤ N := fun j hj => le_trans (Nat.pow_le_pow_right hpp.pos hj) hpL
    have hge : ∀ j, p ^ j ≤ N → j ≤ L := fun j hj => Nat.le_log_of_pow_le hpp.one_lt hj
    rcases Nat.lt_or_ge L 5 with hL | hL
    · interval_cases L
      · simp; split_ifs <;> linarith
      · simp; split_ifs <;> linarith
      · rw [ite_eq_right (fun h => by have := hge 3 h; omega), ite_eq_right (fun h => by have := hge 4 h; omega),
          ite_eq_right (fun h => by have := hge 5 h; omega)]
        norm_num
      · rw [ite_eq_left (hle 3 le_rfl), ite_eq_right (fun h => by have := hge 4 h; omega),
          ite_eq_right (fun h => by have := hge 5 h; omega)]
        norm_num; linarith
      · rw [ite_eq_left (hle 3 (by norm_num)), ite_eq_left (hle 4 le_rfl),
          ite_eq_right (fun h => by have := hge 5 h; omega)]
        norm_num; linarith
    · rw [ite_eq_left (hle 3 (by omega)), ite_eq_left (hle 4 (by omega)), ite_eq_left (hle 5 hL),
        Nat.cast_sub (by omega)]
      push_cast
      nlinarith
  refine (sum_le_sum hcount).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  -- the four sums
  have s1 : ∑ p ∈ P, Real.log p = thetaN (Nat.sqrt N) := rfl
  have sub : ∀ j : ℕ, 0 < j → P.filter (fun p => p ^ j ≤ N) ⊆
      (Icc 1 ⌊(N : ℝ) ^ ((1 : ℝ) / j)⌋₊).filter Nat.Prime := by
    intro j hj p hp
    simp only [hP, mem_filter, mem_Icc] at hp ⊢
    refine ⟨⟨hp.1.1.1, Nat.le_floor ?_⟩, hp.1.2⟩
    have h3 : ((p : ℝ) ^ (j : ℕ)) ≤ N := by exact_mod_cast hp.2
    calc (p : ℝ) = ((p : ℝ) ^ (j : ℕ)) ^ ((1 : ℝ) / j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (by
            exact_mod_cast hj.ne'), Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / j) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
  have s3 : ∑ p ∈ P, (if p ^ 3 ≤ N then Real.log p else 0) ≤ thetaN ⌊(N : ℝ) ^ ((1 / 3) : ℝ)⌋₊ := by
    rw [← sum_filter]
    have := sub 3 (by norm_num); norm_num at this
    exact sum_le_sum_of_subset_of_nonneg this fun p _ _ => Real.log_natCast_nonneg p
  have s4 : ∑ p ∈ P, (if p ^ 4 ≤ N then Real.log p else 0) ≤ thetaN ⌊(N : ℝ) ^ ((1 / 4) : ℝ)⌋₊ := by
    rw [← sum_filter]
    have := sub 4 (by norm_num); norm_num at this
    exact sum_le_sum_of_subset_of_nonneg this fun p _ _ => Real.log_natCast_nonneg p
  have s5 : ∑ p ∈ P, (if p ^ 5 ≤ N then Real.log N else 0) ≤ (N : ℝ) ^ ((1 / 5) : ℝ) * Real.log N := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hlN
    have hs := sub 5 (by norm_num); norm_num at hs
    calc ((P.filter (fun p => p ^ 5 ≤ N)).card : ℝ) ≤
          ((Icc 1 ⌊(N : ℝ) ^ ((1 / 5) : ℝ)⌋₊).filter Nat.Prime).card := by
          exact_mod_cast card_le_card hs
      _ ≤ (Icc 1 ⌊(N : ℝ) ^ ((1 / 5) : ℝ)⌋₊).card := by exact_mod_cast card_filter_le _ _
      _ = ⌊(N : ℝ) ^ ((1 / 5) : ℝ)⌋₊ := by simp
      _ ≤ (N : ℝ) ^ ((1 / 5) : ℝ) := Nat.floor_le (by positivity)
  rw [s1]; linarith


/-- `log x ≤ x/e` for `x > 0`. -/
theorem log_le_div_e {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith


variable [Fact TernaryGoldbach.PlattGRH] in
/-- **`ψ(N) − θ(N) < 1.4262 √N` for `10⁶ ≤ N ≤ 10¹²`.** -/
theorem nonprime_mid {N : ℕ} (h1 : 10 ^ 6 ≤ N) (h2 : N < 10 ^ 12) :
    ∑ m ∈ Icc 1 N, (if m.Prime then 0 else (Λ m : ℝ)) < 1.4262 * √(N : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN' : (1e6 : ℝ) ≤ N := by
    have := (Nat.cast_le (α := ℝ)).2 h1; norm_num at this ⊢; linarith
  refine (nonprime_sum_le4 N hN1).trans_lt ?_
  -- `v = N^{1/12}`
  set v := (N : ℝ) ^ ((1 / 12) : ℝ) with hv
  have hv0 : 0 < v := by positivity
  have hpow : ∀ k : ℕ, (N : ℝ) ^ ((k : ℝ) / 12) = v ^ k := fun k => by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
  have hsq : √(N : ℝ) = v ^ 6 := by rw [Real.sqrt_eq_rpow, ← hpow 6]; norm_num
  have h13 : (N : ℝ) ^ ((1 / 3) : ℝ) = v ^ 4 := by rw [← hpow 4]; norm_num
  have h14 : (N : ℝ) ^ ((1 / 4) : ℝ) = v ^ 3 := by rw [← hpow 3]; norm_num
  have hv3 : 3.162 ≤ v := by
    have : (3.162 : ℝ) ^ (12 : ℕ) ≤ N := by norm_num; linarith
    calc (3.162 : ℝ) = ((3.162 : ℝ) ^ (12 : ℕ)) ^ ((1 / 12) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ v := Real.rpow_le_rpow (by positivity) this (by norm_num)
  -- `θ(√N) ≤ ψ(√N) ≤ √N + N^{1/4}` (`small_table`, `√N < 10⁶`)
  have hsN : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hs12 : 12 ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]; omega
  have hs6 : Nat.sqrt N < 1000000 := Nat.sqrt_lt'.2 (by norm_num; omega)
  have hb := psi_two_sided_small (n := Nat.sqrt N) hs12 (by exact_mod_cast hs6)
  have hpsi : psiN (Nat.sqrt N) ≤ Nat.sqrt N + 1 * √(Nat.sqrt N : ℝ) := by
    unfold psiN; linarith [(abs_le.1 hb).2]
  have hss : √(Nat.sqrt N : ℝ) ≤ v ^ 3 := by
    rw [← h14]
    calc √(Nat.sqrt N : ℝ) ≤ √(√(N : ℝ)) := Real.sqrt_le_sqrt hsN
      _ = (N : ℝ) ^ ((1 / 4) : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  have t2 : thetaN (Nat.sqrt N) ≤ v ^ 6 + 1 * v ^ 3 := by
    have := thetaN_le_psiN (Nat.sqrt N); rw [← hsq]; nlinarith
  have t3 : thetaN ⌊(N : ℝ) ^ ((1 / 3) : ℝ)⌋₊ ≤ 1.03883 * v ^ 4 := by
    refine (thetaN_le_psiN _).trans ((psiN_le_1e6 _ ?h).trans ?_)
    case h =>
      have h12 : (N : ℝ) < 10 ^ 12 := by exact_mod_cast h2
      have := rpow_third_lt h12
      have hfl : (⌊(N : ℝ) ^ ((1 / 3 : ℝ))⌋₊ : ℝ) ≤ (N : ℝ) ^ ((1 / 3 : ℝ)) :=
        Nat.floor_le (by positivity)
      linarith
    rw [← h13]; exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have t4 : thetaN ⌊(N : ℝ) ^ ((1 / 4) : ℝ)⌋₊ ≤ 1.03883 * v ^ 3 := by
    refine (thetaN_le_psiN _).trans ((psiN_le_1e6 _ ?h).trans ?_)
    case h =>
      have h12 : (N : ℝ) < 10 ^ 12 := by exact_mod_cast h2
      have := rpow_quarter_lt h12
      have hfl : (⌊(N : ℝ) ^ ((1 / 4 : ℝ))⌋₊ : ℝ) ≤ (N : ℝ) ^ ((1 / 4 : ℝ)) :=
        Nat.floor_le (by positivity)
      linarith
    rw [← h14]; exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  -- `N^{1/5} log N ≤ 7.3576 N^{1/4}`
  have t5 : (N : ℝ) ^ ((1 / 5) : ℝ) * Real.log N ≤ 7.3576 * v ^ 3 := by
    have hl : Real.log N = 20 * Real.log ((N : ℝ) ^ ((1 / 20) : ℝ)) := by
      rw [Real.log_rpow hN0]; ring
    have hle := log_le_div_e (x := (N : ℝ) ^ ((1 / 20) : ℝ)) (by positivity)
    have he : (20 : ℝ) / Real.exp 1 ≤ 7.3576 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; have := Real.exp_one_gt_d9; linarith
    have hm : (N : ℝ) ^ ((1 / 5) : ℝ) * (N : ℝ) ^ ((1 / 20) : ℝ) = v ^ 3 := by
      rw [← Real.rpow_add hN0, ← h14]; norm_num
    have h15 : 0 ≤ (N : ℝ) ^ ((1 / 5) : ℝ) := by positivity
    have h120 : 0 ≤ (N : ℝ) ^ ((1 / 20) : ℝ) := by positivity
    calc (N : ℝ) ^ ((1 / 5) : ℝ) * Real.log N
        ≤ (N : ℝ) ^ ((1 / 5) : ℝ) * (20 * ((N : ℝ) ^ ((1 / 20) : ℝ) / Real.exp 1)) := by
          rw [hl]; exact mul_le_mul_of_nonneg_left (by linarith) h15
      _ = 20 / Real.exp 1 * ((N : ℝ) ^ ((1 / 5) : ℝ) * (N : ℝ) ^ ((1 / 20) : ℝ)) := by ring
      _ ≤ 7.3576 * v ^ 3 := by
          rw [hm]; exact mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsq]
  have hv3' : 0 < v ^ 3 := by positivity
  have key : 9.39643 + 1.03883 * v < 0.4262 * v ^ 3 := by
    have hw : 0 ≤ v - 3.162 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hw hw) hw, mul_nonneg hw hw]
  have key2 : 9.39643 * v ^ 3 + 1.03883 * v ^ 4 < 0.4262 * v ^ 6 :=
    calc 9.39643 * v ^ 3 + 1.03883 * v ^ 4 = v ^ 3 * (9.39643 + 1.03883 * v) := by ring
      _ < v ^ 3 * (0.4262 * v ^ 3) := mul_lt_mul_of_pos_left key hv3'
      _ = 0.4262 * v ^ 6 := by ring
  linarith


end TernaryGoldbach.Prelim


