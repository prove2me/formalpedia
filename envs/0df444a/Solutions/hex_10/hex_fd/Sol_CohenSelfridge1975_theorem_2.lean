-- Prove2me | solution 1 for CohenSelfridge1975.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:58:53.038065+00:00
-- url     : https://prove2.me/submissions/84bf40d7-7194-4557-8d69-27ba65c05bcb

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace CS2

/-- The 94-digit odd number from p. 81 of Cohen–Selfridge (1975). -/
abbrev M : ℕ :=
  6120669906067276778092115601756625481957616163192298173436854933451240674174209468558999326569

/-! ### Certificates that a number is not a prime power -/

theorem not_pp_two {v q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (h1 : q ∣ v)
    (h2 : r ∣ v) : ¬ IsPrimePow v := by
  intro hv
  obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff _).1 hv
  have e1 := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)
  have e2 := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h2)
  exact hqr (e1.trans e2.symm)

theorem not_pp_val {v q j : ℕ} (hq : q.Prime) (hj : 1 ≤ j) (h1 : q ^ j ∣ v)
    (h2 : ¬ q ^ (j + 1) ∣ v) (hlt : q ^ j < v) : ¬ IsPrimePow v := by
  intro hv
  obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff _).1 hv
  have hqv : q ∣ p ^ k := (dvd_pow_self q (by omega)).trans h1
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqv)
  subst hqp
  have hjk : j ≤ k := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 h1
  have hkj : k ≤ j := by
    by_contra hc
    exact h2 ((Nat.pow_dvd_pow_iff_le_right hq.one_lt).2 (by omega))
  have : k = j := by omega
  subst this
  exact lt_irrefl _ hlt

/-! ### Periodicity of `2^n` -/

theorem pow_period {U m : ℕ} (h : 2 ^ U % m = 1 % m) (n : ℕ) : 2 ^ n % m = 2 ^ (n % U) % m := by
  have h' : (2 ^ U) ^ (n / U) ≡ 1 ^ (n / U) [MOD m] := Nat.ModEq.pow _ h
  rw [one_pow] at h'
  have := h'.mul_right (2 ^ (n % U))
  rw [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
  exact this

theorem sum_period {U m : ℕ} (h : 2 ^ U % m = 1 % m) (n : ℕ) :
    (M + 2 ^ n) % m = (M + 2 ^ (n % U)) % m := by
  rw [Nat.add_mod, pow_period h n, ← Nat.add_mod]

/-! ### Sums `M + 2^n` -/

/-- Boolean certificate check for one covering prime `q` of the sums. -/
def chkS (q : ℕ) (rs : List ℕ) (U h b : ℕ) : Bool :=
  (List.range U).all fun t => t % h != b ||
    ((M + 2 ^ t) % q == 0 && ((M + 2 ^ t) % (q * q) != 0 || rs.any fun r => (M + 2 ^ t) % r == 0))

theorem chkS_sound (q : ℕ) (rs : List ℕ) (U h b : ℕ) (hq : q.Prime)
    (hrs : ∀ r ∈ rs, r.Prime ∧ r ≠ q) (hU : 0 < U) (hhU : h ∣ U)
    (hper : ∀ m ∈ (q * q) :: rs, 2 ^ U % m = 1 % m) (hqM : q < M)
    (hc : chkS q rs U h b = true) (n : ℕ) (hn : n % h = b) : ¬ IsPrimePow (M + 2 ^ n) := by
  have ht : n % U < U := Nat.mod_lt _ hU
  have hth : n % U % h = b := by rw [Nat.mod_mod_of_dvd _ hhU]; exact hn
  have hcheck := List.all_eq_true.1 hc (n % U) (List.mem_range.2 ht)
  simp only [hth, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hcheck
  obtain ⟨hq0, hrest⟩ := hcheck
  have hqq := sum_period (hper (q * q) (List.mem_cons_self ..)) n
  have hq1 : (M + 2 ^ n) % q = 0 := by
    have : q ∣ q * q := dvd_mul_left q q
    rw [← Nat.mod_mod_of_dvd _ this, hqq, Nat.mod_mod_of_dvd _ this, hq0]
  have hlt : q < M + 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  rcases hrest with h2 | ⟨r, hr, hr0⟩
  · refine not_pp_val (j := 1) hq le_rfl (by simpa using Nat.dvd_of_mod_eq_zero hq1) ?_
      (by simpa using hlt)
    rw [pow_two, Nat.dvd_iff_mod_eq_zero, hqq]
    exact h2
  · obtain ⟨hrP, hrq⟩ := hrs r hr
    have hrr := sum_period (hper r (List.mem_cons_of_mem _ hr)) n
    exact not_pp_two hq hrP (Ne.symm hrq) (Nat.dvd_of_mod_eq_zero hq1)
      (Nat.dvd_of_mod_eq_zero (by rw [hrr]; exact hr0))


/-- Sum check for `q = 3`, allowing valuation exactly `2` (uses `27`). -/
def chkS3 (rs : List ℕ) (U : ℕ) : Bool :=
  (List.range U).all fun t => t % 2 != 1 ||
    ((M + 2 ^ t) % 3 == 0 && ((M + 2 ^ t) % 9 != 0 || (M + 2 ^ t) % 27 != 0 ||
      rs.any fun r => (M + 2 ^ t) % r == 0))

theorem chkS3_sound (rs : List ℕ) (U : ℕ) (hrs : ∀ r ∈ rs, r.Prime ∧ r ≠ 3) (hU : 0 < U)
    (h2U : 2 ∣ U) (hper : ∀ m ∈ 27 :: rs, 2 ^ U % m = 1 % m)
    (hc : chkS3 rs U = true) (n : ℕ) (hn : n % 2 = 1) : ¬ IsPrimePow (M + 2 ^ n) := by
  have ht : n % U < U := Nat.mod_lt _ hU
  have hth : n % U % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2U]; exact hn
  have hcheck := List.all_eq_true.1 hc (n % U) (List.mem_range.2 ht)
  simp only [hth, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hcheck
  obtain ⟨hq0, hrest⟩ := hcheck
  have h27 := sum_period (hper 27 (List.mem_cons_self ..)) n
  have hm : ∀ k, k ∣ 27 → (M + 2 ^ n) % k = (M + 2 ^ (n % U)) % k := fun k hk => by
    rw [← Nat.mod_mod_of_dvd _ hk, h27, Nat.mod_mod_of_dvd _ hk]
  have h3 : (M + 2 ^ n) % 3 = 0 := by rw [hm 3 (by norm_num)]; exact hq0
  have p3 : Nat.Prime 3 := by norm_num
  have hM : 27 < M := by decide
  have hlt : 27 < M + 2 ^ n := Nat.lt_of_lt_of_le hM (Nat.le_add_right _ _)
  have hlt1 : 3 ^ 1 < M + 2 ^ n := lt_trans (by decide : 3 ^ 1 < 27) hlt
  have hlt2 : 3 ^ 2 < M + 2 ^ n := lt_trans (by decide : 3 ^ 2 < 27) hlt
  rcases hrest with (h9 | h27') | ⟨r, hr, hr0⟩
  · refine not_pp_val (j := 1) p3 le_rfl (by simpa using Nat.dvd_of_mod_eq_zero h3) ?_ hlt1
    rw [show (3 : ℕ) ^ (1 + 1) = 9 by norm_num, Nat.dvd_iff_mod_eq_zero, hm 9 (by norm_num)]
    exact h9
  · by_cases h9 : (M + 2 ^ (n % U)) % 9 = 0
    · refine not_pp_val (j := 2) p3 (by norm_num) ?_ ?_ hlt2
      · rw [show (3 : ℕ) ^ 2 = 9 by norm_num, Nat.dvd_iff_mod_eq_zero, hm 9 (by norm_num)]
        exact h9
      · rw [show (3 : ℕ) ^ (2 + 1) = 27 by norm_num, Nat.dvd_iff_mod_eq_zero, hm 27 (by norm_num)]
        exact h27'
    · refine not_pp_val (j := 1) p3 le_rfl (by simpa using Nat.dvd_of_mod_eq_zero h3) ?_ hlt1
      rw [show (3 : ℕ) ^ (1 + 1) = 9 by norm_num, Nat.dvd_iff_mod_eq_zero, hm 9 (by norm_num)]
      exact h9
  · obtain ⟨hrP, hrq⟩ := hrs r hr
    have hrr := sum_period (hper r (List.mem_cons_of_mem _ hr)) n
    exact not_pp_two p3 hrP (Ne.symm hrq) (Nat.dvd_of_mod_eq_zero h3)
      (Nat.dvd_of_mod_eq_zero (by rw [hrr]; exact hr0))

/-! ### Differences `M - 2^n` (in `ℤ`) -/

def chkD (X q : ℕ) (rs : List ℕ) (U h b : ℕ) : Bool :=
  (List.range U).all fun t => t % h != b ||
    (((X : ℤ) - 2 ^ t) % q == 0 && (((X : ℤ) - 2 ^ t) % (q * q : ℕ) != 0 ||
      rs.any fun r => ((X : ℤ) - 2 ^ t) % r == 0))

theorem diff_period (X : ℕ) {U m : ℕ} (h : 2 ^ U % m = 1 % m) (n : ℕ) :
    ((X : ℤ) - 2 ^ n) % m = ((X : ℤ) - 2 ^ (n % U)) % m := by
  have hp := pow_period h n
  have : ((2 : ℤ) ^ n) % m = ((2 : ℤ) ^ (n % U)) % m := by
    have e1 : ((2 ^ n : ℕ) : ℤ) % m = ((2 ^ (n % U) : ℕ) : ℤ) % m := by
      rw [← Int.natCast_mod, ← Int.natCast_mod, hp]
    simpa using e1
  rw [Int.sub_emod, this, ← Int.sub_emod]

theorem chkD_sound (X q : ℕ) (rs : List ℕ) (U h b : ℕ) (hq : q.Prime)
    (hrs : ∀ r ∈ rs, r.Prime ∧ r ≠ q) (hU : 0 < U) (hhU : h ∣ U)
    (hper : ∀ m ∈ (q * q) :: rs, 2 ^ U % m = 1 % m)
    (hlarge : ∀ n : ℕ, q < ((X : ℤ) - 2 ^ n).natAbs)
    (hc : chkD X q rs U h b = true) (n : ℕ) (hn : n % h = b) :
    ¬ IsPrimePow ((X : ℤ) - 2 ^ n).natAbs := by
  have ht : n % U < U := Nat.mod_lt _ hU
  have hth : n % U % h = b := by rw [Nat.mod_mod_of_dvd _ hhU]; exact hn
  have hcheck := List.all_eq_true.1 hc (n % U) (List.mem_range.2 ht)
  simp only [hth, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hcheck
  obtain ⟨hq0, hrest⟩ := hcheck
  have hqq := diff_period X (hper (q * q) (List.mem_cons_self ..)) n
  have hq1 : (q : ℤ) ∣ (X : ℤ) - 2 ^ n := by
    have hd : ((q : ℕ) : ℤ) ∣ ((q * q : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left q q
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_emod_of_dvd _ hd, hqq, Int.emod_emod_of_dvd _ hd]
    exact hq0
  have hq1' : q ∣ ((X : ℤ) - 2 ^ n).natAbs := Int.natCast_dvd.1 hq1
  rcases hrest with h2 | ⟨r, hr, hr0⟩
  · refine not_pp_val (j := 1) hq le_rfl (by simpa using hq1') ?_ (by simpa using hlarge n)
    rw [pow_two, ← Int.natCast_dvd]
    intro hd
    apply h2
    have := Int.emod_eq_zero_of_dvd hd
    rw [hqq] at this
    exact_mod_cast this
  · obtain ⟨hrP, hrq⟩ := hrs r hr
    have hrr := diff_period X (hper r (List.mem_cons_of_mem _ hr)) n
    have : (r : ℤ) ∣ (X : ℤ) - 2 ^ n := Int.dvd_of_emod_eq_zero (by rw [hrr]; exact hr0)
    exact not_pp_two hq hrP (Ne.symm hrq) hq1' (Int.natCast_dvd.1 this)

set_option exponentiation.threshold 400 in
/-- `|M - 2^n|` is large for every `n`. -/
theorem absdiff_large (n : ℕ) : 109561 < ((M : ℤ) - 2 ^ n).natAbs := by
  rcases Nat.lt_or_ge n 312 with hn | hn
  · have h1 : 2 ^ n ≤ 2 ^ 311 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℤ) ^ n ≤ 2 ^ 311 := by exact_mod_cast h1
    have h3 : (2 : ℤ) ^ 311 + 109562 ≤ (M : ℤ) := by norm_num [M]
    omega
  · have h1 : 2 ^ 312 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h2 : (2 : ℤ) ^ 312 ≤ 2 ^ n := by exact_mod_cast h1
    have h3 : (M : ℤ) + 109562 ≤ (2 : ℤ) ^ 312 := by norm_num [M]
    omega


/-! ### Instances -/

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s5 (n : ℕ) (hn : n % 4 = 0) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS_sound 5 [11] 20 4 0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s17 (n : ℕ) (hn : n % 8 = 6) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS_sound 17 [137] 136 8 6 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s13 (n : ℕ) (hn : n % 12 = 2) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS_sound 13 [53] 156 12 2 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s97 (n : ℕ) (hn : n % 48 = 34) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS_sound 97 [389] 4656 48 34 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s257 (n : ℕ) (hn : n % 16 = 10) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS_sound 257 [673, 241, 13] 12336 16 10 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s241 (n : ℕ) (hn : n % 24 = 18) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS_sound 241 [1447] 5784 24 18 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem s3 (n : ℕ) (hn : n % 2 = 1) : ¬ IsPrimePow (M + 2 ^ n) :=
  chkS3_sound [37, 109] 36 (by decide) (by norm_num) (by norm_num) (by decide) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d3 (n : ℕ) (hn : n % 2 = 0) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 3 [5, 13] 12 2 0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d7 (n : ℕ) (hn : n % 3 = 0) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 7 [43, 3] 42 3 0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d109 (n : ℕ) (hn : n % 36 = 17) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 109 [2617] 3924 36 17 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d37 (n : ℕ) (hn : n % 36 = 35) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 37 [149] 1332 36 35 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d19 (n : ℕ) (hn : n % 18 = 11) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 19 [571] 342 18 11 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d73 (n : ℕ) (hn : n % 9 = 5) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 73 [439] 657 9 5 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d331 (n : ℕ) (hn : n % 30 = 25) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 331 [1987] 9930 30 25 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d41 (n : ℕ) (hn : n % 20 = 1) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 41 [83] 820 20 1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d61 (n : ℕ) (hn : n % 60 = 31) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 61 [1321] 3660 60 31 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d31 (n : ℕ) (hn : n % 5 = 2) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 31 [311] 155 5 2 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d11 (n : ℕ) (hn : n % 10 = 3) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 11 [23] 110 10 3 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 20000 in
theorem d151 (n : ℕ) (hn : n % 15 = 4) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs :=
  chkD_sound M 151 [907, 3] 4530 15 4 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (fun n => lt_of_le_of_lt (by norm_num) (absdiff_large n)) (by decide) n hn

theorem cover_sum (n : ℕ) : n % 2 = 1 ∨ n % 4 = 0 ∨ n % 8 = 6 ∨ n % 12 = 2 ∨ n % 48 = 34 ∨
    n % 16 = 10 ∨ n % 24 = 18 := by
  have e : ∀ m : ℕ, m ∣ 48 → n % m = n % 48 % m := fun m hm => (Nat.mod_mod_of_dvd n hm).symm
  rw [e 2 (by norm_num), e 4 (by norm_num), e 8 (by norm_num), e 12 (by norm_num),
    e 16 (by norm_num), e 24 (by norm_num)]
  have h1 : n % 48 < 48 := Nat.mod_lt _ (by norm_num)
  generalize n % 48 = r at h1 ⊢
  interval_cases r <;> decide

theorem cover_diff (n : ℕ) : n % 2 = 0 ∨ n % 3 = 0 ∨ n % 36 = 17 ∨ n % 36 = 35 ∨ n % 18 = 11 ∨
    n % 9 = 5 ∨ n % 30 = 25 ∨ n % 20 = 1 ∨ n % 60 = 31 ∨ n % 5 = 2 ∨ n % 10 = 3 ∨
    n % 15 = 4 := by
  have e : ∀ m : ℕ, m ∣ 180 → n % m = n % 180 % m := fun m hm => (Nat.mod_mod_of_dvd n hm).symm
  rw [e 2 (by norm_num), e 3 (by norm_num), e 36 (by norm_num), e 18 (by norm_num),
    e 9 (by norm_num), e 30 (by norm_num), e 20 (by norm_num), e 60 (by norm_num),
    e 5 (by norm_num), e 10 (by norm_num), e 15 (by norm_num)]
  have h1 : n % 180 < 180 := Nat.mod_lt _ (by norm_num)
  generalize n % 180 = r at h1 ⊢
  interval_cases r <;> decide

theorem sum_npp (n : ℕ) : ¬ IsPrimePow (M + 2 ^ n) := by
  rcases cover_sum n with h | h | h | h | h | h | h
  exacts [s3 n h, s5 n h, s17 n h, s13 n h, s97 n h, s257 n h, s241 n h]

theorem diff_npp (n : ℕ) : ¬ IsPrimePow ((M : ℤ) - 2 ^ n).natAbs := by
  rcases cover_diff n with h | h | h | h | h | h | h | h | h | h | h | h
  exacts [d3 n h, d7 n h, d109 n h, d37 n h, d19 n h, d73 n h, d331 n h, d41 n h, d61 n h,
    d31 n h, d11 n h, d151 n h]

end CS2

open CS2

theorem solution :
    ∃ x : ℕ, Odd x ∧ ∀ n q : ℕ, IsPrimePow q →
      x ≠ 2 ^ n + q ∧ x + 2 ^ n ≠ q ∧ x + q ≠ 2 ^ n := by
  refine ⟨M, by decide, fun n q hq => ⟨fun h => ?_, fun h => sum_npp n (h ▸ hq), fun h => ?_⟩⟩
  · apply diff_npp n
    have e : ((M : ℤ) - 2 ^ n).natAbs = q := by
      have : (M : ℤ) = 2 ^ n + q := by exact_mod_cast h
      rw [this]; simp
    rw [e]; exact hq
  · apply diff_npp n
    have e : ((M : ℤ) - 2 ^ n).natAbs = q := by
      have : (M : ℤ) + q = 2 ^ n := by exact_mod_cast h
      rw [show (M : ℤ) - 2 ^ n = -(q : ℤ) by linarith]; simp
    rw [e]; exact hq

