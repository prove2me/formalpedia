-- Prove2me | solution 2 for non_wieferich_prime_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-12T21:07:23.550605+00:00
-- url     : https://prove2.me/submissions/bf194917-14f3-4415-80b4-7207d1325878
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_b6.hex_53.Thm_abc_conjecture

/-- If `p ∣ 2^n - 1` but `p² ∤ 2^n - 1`, then `p` is non-Wieferich (lifting the exponent). -/
private lemma key (p n : ℕ) (hp : p.Prime) (h1 : (p : ℤ) ∣ 2 ^ n - 1)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ 2 ^ n - 1) : ¬ (p : ℤ) ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hx : ¬ (p : ℤ) ∣ 2 ^ n := by
    intro hd
    have := dvd_sub hd h1
    simp only [sub_sub_cancel] at this
    exact hpz.not_dvd_one this
  have hq : (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ n) ^ (p - 1) - 1 ^ (p - 1) := by
    rw [one_pow, ← pow_mul, mul_comm, pow_mul]
    exact h.trans (by simpa using sub_dvd_pow_sub_pow ((2 : ℤ) ^ (p - 1)) 1 n)
  have hn : ¬ (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    intro hd
    have h1 : 1 ≤ p := hp.one_le
    have hp2 : 2 ≤ p := hp.two_le
    have := Int.natCast_dvd_natCast.mp hd
    have := Nat.le_of_dvd (by omega) this
    omega
  have e := emultiplicity_pow_sub_pow_of_prime (y := 1) hpz (by simpa using h1) hx hn
  rw [pow_dvd_iff_le_emultiplicity, e, ← pow_dvd_iff_le_emultiplicity] at hq
  exact h2 (by simpa using hq)

/-- Primes dividing `N` exactly once lie in `S`: then `rad N ^ 2 ≤ (∏ S)^2 * N`. -/
private lemma rad_sq_le (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : ∀ p ∈ N.primeFactors, ¬ p ^ 2 ∣ N → p ∈ S) (hN : N ≠ 0) :
    radical N ^ 2 ≤ (∏ p ∈ S, p) ^ 2 * N := by
  classical
  unfold radical
  rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => p ^ 2 ∣ N), mul_pow]
  have hA : (∏ p ∈ N.primeFactors.filter (fun p => p ^ 2 ∣ N), p) ^ 2 ≤ N := by
    rw [← Finset.prod_pow]
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Finset.prod_dvd_of_isRelPrime ?_ ?_)
    · intro p hp q hq hpq
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes hp' hq').2 hpq).pow 2 2)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  have hB : ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ^ 2 ∣ N), p ≤ ∏ p ∈ S, p := by
    refine Finset.prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (hS p hp).one_le)
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact h p hp1 hp2
  calc _ ≤ N * (∏ p ∈ S, p) ^ 2 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hB 2)
    _ = _ := mul_comm _ _

/-- `rad (1 * N * 2^n) ≤ 2 * rad N`. -/
private lemma rad_le (N n : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) :
    radical (1 * N * 2 ^ n) ≤ 2 * radical N := by
  unfold radical
  rw [one_mul, Nat.primeFactors_mul hN (by positivity), Nat.primeFactors_prime_pow hn Nat.prime_two]
  have := Finset.prod_union_inter (f := fun p : ℕ => p) (s₁ := N.primeFactors) (s₂ := {2})
  rw [Finset.prod_singleton] at this
  have h1 : 1 ≤ ∏ p ∈ N.primeFactors ∩ {2}, p :=
    Finset.one_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le)
  nlinarith [this, h1, Nat.zero_le (∏ p ∈ N.primeFactors ∪ {2}, p)]

theorem solution : {p : ℕ | Nat.Prime p ∧ ¬((p : ℤ)^2 ∣ 2^(p - 1) - 1)}.Infinite := by
  intro hfin
  set M : ℕ := ∏ p ∈ hfin.toFinset, p with hM
  have hSp : ∀ p ∈ hfin.toFinset, p.Prime := fun p hp => (hfin.mem_toFinset.mp hp).1
  -- the squared radical bound for N = 2^n - 1
  have hbound : ∀ n : ℕ, n ≠ 0 → radical (2 ^ n - 1) ^ 2 ≤ M ^ 2 * 2 ^ n := by
    intro n hn
    have hpos : 0 < 2 ^ n := by positivity
    have hN : 2 ^ n - 1 ≠ 0 := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hn)
      omega
    refine (rad_sq_le (2 ^ n - 1) hfin.toFinset hSp ?_ hN).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    intro p hp hnd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : (p : ℤ) ∣ 2 ^ n - 1 := by
      have := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
      rwa [Nat.cast_sub (by omega)] at this
    have h2 : ¬ (p : ℤ) ^ 2 ∣ 2 ^ n - 1 := by
      intro hd
      apply hnd
      have : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; exact hd
      exact Int.natCast_dvd_natCast.mp this
    exact hfin.mem_toFinset.mpr ⟨hpp, key p n hpp h1 h2⟩
  have habc := abc_conjecture (1 / 2) (by norm_num)
  set E := {abc : ℕ × ℕ × ℕ |
        let a := abc.1; let b := abc.2.1; let c := abc.2.2
        0 < a ∧ 0 < b ∧ 0 < c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
        a + b = c ∧
        (c : ℝ) > (radical (a * b * c) : ℝ) ^ (1 + 1 / 2 : ℝ)} with hE
  have hinj : Function.Injective (fun n : ℕ => ((1, 2 ^ n - 1, 2 ^ n) : ℕ × ℕ × ℕ)) := by
    intro a b hab
    simpa using (Nat.pow_right_injective (le_refl 2)) (congrArg (fun x => x.2.2) hab)
  have hF := habc.preimage hinj.injOn
  obtain ⟨b, hb⟩ := hF.bddAbove
  set n := max b (64 * (M ^ 2) ^ 3) + 1 with hn
  have hnb : b < n := by omega
  have hnotE : (1, 2 ^ n - 1, 2 ^ n) ∉ E := fun h => absurd (hb h) (by omega)
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 < 2 ^ n := by positivity
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnot : ¬ ((2 ^ n : ℕ) : ℝ) > (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ^ (1 + 1 / 2 : ℝ) := by
    intro hgt
    apply hnotE
    simp only [hE, Set.mem_setOf_eq]
    refine ⟨by norm_num, by omega, hpos, by simp, ?_, by simp, by omega, hgt⟩
    have : (2 ^ n - 1) + 1 = 2 ^ n := by omega
    rw [← this]
    simp
  push_neg at hnot
  set r := radical (1 * (2 ^ n - 1) * 2 ^ n) with hr
  set R := radical (2 ^ n - 1) with hR
  have hrR : r ≤ 2 * R := rad_le _ _ hn0 (by omega)
  have hsq : ((2 ^ n : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
    calc ((2 ^ n : ℕ) : ℝ) ^ 2 ≤ ((r : ℝ) ^ (1 + 1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = (r : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  have hsq' : (2 ^ n) ^ 2 ≤ r ^ 3 := by exact_mod_cast hsq
  have hR2 := hbound n hn0
  have h4 : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8' : (8 : ℕ) ^ n = (2 ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h6 : ((2 ^ n) ^ 2) ^ 2 ≤ 64 * (M ^ 2) ^ 3 * (2 ^ n) ^ 3 := by
    calc ((2 ^ n) ^ 2) ^ 2 ≤ (r ^ 3) ^ 2 := Nat.pow_le_pow_left hsq' 2
      _ ≤ ((2 * R) ^ 3) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hrR 3) 2
      _ = 64 * (R ^ 2) ^ 3 := by ring
      _ ≤ 64 * (M ^ 2 * 2 ^ n) ^ 3 := by gcongr
      _ = 64 * (M ^ 2) ^ 3 * (2 ^ n) ^ 3 := by ring
  have h7 : 2 ^ n * (2 ^ n) ^ 3 ≤ 64 * (M ^ 2) ^ 3 * (2 ^ n) ^ 3 := by
    calc 2 ^ n * (2 ^ n) ^ 3 = ((2 ^ n) ^ 2) ^ 2 := by ring
      _ ≤ _ := h6
  have h8 : 2 ^ n ≤ 64 * (M ^ 2) ^ 3 := Nat.le_of_mul_le_mul_right h7 (by positivity)
  have := Nat.lt_two_pow_self (n := n)
  omega
