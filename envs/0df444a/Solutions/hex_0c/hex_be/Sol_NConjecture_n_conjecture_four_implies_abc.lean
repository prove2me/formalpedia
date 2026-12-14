-- Prove2me | solution 1 for NConjecture.n_conjecture_four_implies_abc
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T16:50:56.625916+00:00
-- url     : https://prove2.me/submissions/6393d0c0-4710-4c4f-951c-f29e68a990e3

import Mathlib
import Definitions.hex_2b.hex_1f.Def_NConjecture_Defs

open scoped BigOperators

namespace NConjecture

/-!
## The cube tuple of an abc triple

For `a + b = c` the identity `a³ + b³ + 3abc = c³` converts an abc triple into an admissible
`4`-tuple `(a³, b³, 3abc, −c³)` whose radical is that of `3abc`.  The `n = 4` instance of the
Browkin–Brzeziński conjecture has exponent `2·4 − 5 = 3`, so it bounds `c³` by
`rad(abc)^{3+ε}`, i.e. abc with exponent `1 + ε/3`.

All three admissibility conditions are immediate from the signs of the entries: the three
entries `a³, b³, 3abc` are positive and the fourth is negative, so a nonempty proper subsum is
positive when it avoids `−c³` and negative when it contains it (its complement is then a
nonempty sum of positive entries).
-/

/-- The `4`-tuple `(a³, b³, 3abc, −c³)` associated to an abc triple. -/
private def cubeTuple (a b c : ℕ) : Fin 4 → ℤ :=
  ![((a : ℤ) ^ 3), ((b : ℤ) ^ 3), 3 * (a : ℤ) * (b : ℤ) * (c : ℤ), -(((c : ℤ)) ^ 3)]

private lemma cubeTuple_apply_zero (a b c : ℕ) : cubeTuple a b c 0 = (a : ℤ) ^ 3 := rfl
private lemma cubeTuple_apply_one (a b c : ℕ) : cubeTuple a b c 1 = (b : ℤ) ^ 3 := rfl
private lemma cubeTuple_apply_two (a b c : ℕ) :
    cubeTuple a b c 2 = 3 * (a : ℤ) * (b : ℤ) * (c : ℤ) := rfl
private lemma cubeTuple_apply_three (a b c : ℕ) :
    cubeTuple a b c 3 = -(((c : ℤ)) ^ 3) := rfl

private lemma cubeTuple_sum {a b c : ℕ} (h : a + b = c) :
    ∑ i, cubeTuple a b c i = 0 := by
  have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast h.symm
  rw [Fin.sum_univ_four, cubeTuple_apply_zero, cubeTuple_apply_one, cubeTuple_apply_two,
    cubeTuple_apply_three, hcZ]
  ring

private lemma cubeTuple_natAbs_zero (a b c : ℕ) : (cubeTuple a b c 0).natAbs = a ^ 3 := by
  simp [cubeTuple]

private lemma cubeTuple_natAbs_one (a b c : ℕ) : (cubeTuple a b c 1).natAbs = b ^ 3 := by
  simp [cubeTuple]

private lemma cubeTuple_natAbs_two (a b c : ℕ) :
    (cubeTuple a b c 2).natAbs = 3 * a * b * c := by
  have h : cubeTuple a b c 2 = ((3 * a * b * c : ℕ) : ℤ) := by simp [cubeTuple]
  rw [h, Int.natAbs_natCast]

private lemma cubeTuple_natAbs_three (a b c : ℕ) : (cubeTuple a b c 3).natAbs = c ^ 3 := by
  simp [cubeTuple]

private lemma cubeTuple_gcd {a b c : ℕ} (hab : Nat.Coprime a b) :
    Finset.univ.gcd (fun i => (cubeTuple a b c i).natAbs) = 1 := by
  have hg0 : Finset.univ.gcd (fun i => (cubeTuple a b c i).natAbs) ∣ a ^ 3 := by
    have h := Finset.gcd_dvd (s := (Finset.univ : Finset (Fin 4)))
      (f := fun i => (cubeTuple a b c i).natAbs) (b := (0 : Fin 4)) (by simp)
    rwa [cubeTuple_natAbs_zero] at h
  have hg1 : Finset.univ.gcd (fun i => (cubeTuple a b c i).natAbs) ∣ b ^ 3 := by
    have h := Finset.gcd_dvd (s := (Finset.univ : Finset (Fin 4)))
      (f := fun i => (cubeTuple a b c i).natAbs) (b := (1 : Fin 4)) (by simp)
    rwa [cubeTuple_natAbs_one] at h
  have hdvd : Finset.univ.gcd (fun i => (cubeTuple a b c i).natAbs) ∣ Nat.gcd (a ^ 3) (b ^ 3) :=
    Nat.dvd_gcd hg0 hg1
  have hcop : Nat.Coprime (a ^ 3) (b ^ 3) := by
    have h1 : Nat.Coprime (a ^ 3) b := (Nat.coprime_pow_left_iff (by norm_num) a b).2 hab
    exact (Nat.coprime_pow_right_iff (by norm_num) (a ^ 3) b).2 h1
  rw [hcop.gcd_eq_one] at hdvd
  exact Nat.dvd_one.mp hdvd

private lemma cubeTuple_subsums {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b = c) :
    ∀ s : Finset (Fin 4), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, cubeTuple a b c i ≠ 0 := by
  -- every nonempty subset of `{0, 1, 2}` has a strictly positive sum
  have hpos : ∀ t : Finset (Fin 4), t.Nonempty → (∀ i ∈ t, i ≠ 3) →
      0 < ∑ i ∈ t, cubeTuple a b c i := by
    intro t ht hne
    refine Finset.sum_pos ?_ ht
    intro i hi
    have hi3 : i ≠ 3 := hne i hi
    fin_cases i
    · show (0 : ℤ) < cubeTuple a b c 0
      simp [cubeTuple]
      positivity
    · show (0 : ℤ) < cubeTuple a b c 1
      simp [cubeTuple]
      positivity
    · show (0 : ℤ) < cubeTuple a b c 2
      simp [cubeTuple]
      positivity
    · exact absurd rfl hi3
  have hsum : ∑ i, cubeTuple a b c i = 0 := cubeTuple_sum h
  intro s hs hsu
  by_cases h3 : (3 : Fin 4) ∈ s
  · -- the complement is a nonempty set of positive entries, so the sum over `s` is negative
    have hcne : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      exact hsu ((Finset.compl_eq_empty_iff s).mp he)
    have hcpos : 0 < ∑ i ∈ sᶜ, cubeTuple a b c i :=
      hpos sᶜ hcne (fun i hi => by
        have hi' : i ∉ s := Finset.mem_compl.mp hi
        rintro rfl
        exact hi' h3)
    have hsplit : ∑ i ∈ s, cubeTuple a b c i + ∑ i ∈ sᶜ, cubeTuple a b c i = 0 := by
      rw [Finset.sum_add_sum_compl, hsum]
    intro hzero
    rw [hzero, zero_add] at hsplit
    linarith
  · have hspos : 0 < ∑ i ∈ s, cubeTuple a b c i :=
      hpos s hs (fun i hi hi3 => h3 (hi3 ▸ hi))
    intro hzero
    rw [hzero] at hspos
    exact lt_irrefl 0 hspos

private lemma cubeTuple_admissible {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (h : a + b = c) : admissible 4 (cubeTuple a b c) :=
  ⟨cubeTuple_sum h, cubeTuple_gcd hab, cubeTuple_subsums ha hb hc h⟩

/-- `radical` is monotone for divisibility. -/
private lemma radical_le_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    Brocard.radical m ≤ Brocard.radical n := by
  refine Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn) (fun i _ => by positivity) ?_
  intro p hp _
  exact Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp)

/-- `radical (3 n) ≤ 3 radical n`. -/
private lemma radical_three_mul_le (n : ℕ) (hn : n ≠ 0) :
    Brocard.radical (3 * n) ≤ 3 * Brocard.radical n := by
  simp only [Brocard.radical]
  rw [Nat.primeFactors_mul (by norm_num) hn, Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
    Finset.singleton_union]
  by_cases hmem : (3 : ℕ) ∈ n.primeFactors
  · rw [Finset.insert_eq_of_mem hmem]
    have h1 : 1 ≤ ∏ p ∈ n.primeFactors, p := by
      refine Finset.one_le_prod ?_
      intro p hp
      exact Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp)
    nlinarith
  · rw [Finset.prod_insert hmem]

/-- The radical of the cube tuple is bounded by `3 rad(abc)`. -/
private lemma cubeTuple_radical_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Brocard.radical (∏ i, (cubeTuple a b c i).natAbs) ≤ 3 * Brocard.radical (a * b * c) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  have habc0 : a * b * c ≠ 0 := by
    refine Nat.mul_ne_zero (Nat.mul_ne_zero ha0 hb0) hc0
  have hPval : ∏ i, (cubeTuple a b c i).natAbs = 3 * (a * b * c) ^ 4 := by
    rw [Fin.prod_univ_four, cubeTuple_natAbs_zero, cubeTuple_natAbs_one, cubeTuple_natAbs_two,
      cubeTuple_natAbs_three]
    ring
  have hpf : (3 * (a * b * c) ^ 4).primeFactors = (3 * (a * b * c)).primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) (by positivity),
      Nat.primeFactors_mul (by norm_num) habc0,
      Nat.primeFactors_pow (a * b * c) (by norm_num : (4 : ℕ) ≠ 0)]
  rw [hPval]
  calc Brocard.radical (3 * (a * b * c) ^ 4) = Brocard.radical (3 * (a * b * c)) := by
        simp only [Brocard.radical, hpf]
    _ ≤ 3 * Brocard.radical (a * b * c) := radical_three_mul_le (a * b * c) habc0

end NConjecture

open NConjecture

/-- **The `n = 4` case of the Browkin–Brzeziński `n`-conjecture implies abc.** -/
theorem solution (h : conjAt 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
        a + b = c →
        (c : ℝ) < K * (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) ^ (1 + ε) := by
  classical
  obtain ⟨C, hCpos, hC⟩ := h (3 * ε) (by positivity)
  refine ⟨(C * (3 : ℝ) ^ (3 + 3 * ε) + 1) ^ ((1 : ℝ) / 3), ?_, ?_⟩
  · positivity
  intro a b c ha hb hc hab hbc hac heq
  have hadm : admissible 4 (cubeTuple a b c) := cubeTuple_admissible ha hb hc hab heq
  have hbound := hC (cubeTuple a b c) hadm
  -- the exponent is `2 * 4 - 5 + 3 ε = 3 + 3 ε`
  have hexp : 2 * ((4 : ℕ) : ℝ) - 5 + 3 * ε = 3 + 3 * ε := by norm_num
  rw [hexp] at hbound
  set R : ℕ := Brocard.radical (∏ i, (cubeTuple a b c i).natAbs) with hRdef
  have hcut : ((c : ℝ)) ^ 3 ≤ C * ((R : ℝ)) ^ (3 + 3 * ε) := by
    refine le_trans ?_ hbound
    have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin 4)))
      (f := fun i => (cubeTuple a b c i).natAbs) (Finset.mem_univ (3 : Fin 4))
    rw [cubeTuple_natAbs_three] at hle
    calc ((c : ℝ)) ^ 3 = ((c ^ 3 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((Finset.univ.sup (fun i => (cubeTuple a b c i).natAbs) : ℕ) : ℝ) := by
          exact_mod_cast hle
  have hrad : R ≤ 3 * Brocard.radical (a * b * c) := cubeTuple_radical_le ha hb hc
  set Sr : ℝ := ∏ p ∈ (a * b * c).primeFactors, (p : ℝ) with hSr
  have hScast : (Brocard.radical (a * b * c) : ℝ) = Sr := by
    simp only [Brocard.radical, hSr]
    exact Nat.cast_prod (fun p : ℕ => p) _
  have hS0R : (0 : ℝ) ≤ Sr := by
    rw [hSr]
    positivity
  have hRS : (R : ℝ) ≤ 3 * Sr := by
    have h1 : (R : ℝ) ≤ 3 * (Brocard.radical (a * b * c) : ℝ) := by exact_mod_cast hrad
    simpa [hScast] using h1
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
  have hc3 : (0 : ℝ) < ((c : ℝ)) ^ 3 := by positivity
  have hA : ((c : ℝ)) ^ 3 ≤ (C * (3 : ℝ) ^ (3 + 3 * ε)) * (Sr ^ (1 + ε)) ^ 3 := by
    calc ((c : ℝ)) ^ 3 ≤ C * ((R : ℝ)) ^ (3 + 3 * ε) := hcut
      _ ≤ C * (3 * Sr) ^ (3 + 3 * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ hCpos.le
          exact Real.rpow_le_rpow hR0 hRS (by positivity)
      _ = (C * (3 : ℝ) ^ (3 + 3 * ε)) * (Sr ^ (1 + ε)) ^ 3 := by
          rw [Real.mul_rpow (by norm_num) hS0R]
          have hpow : (Sr ^ (1 + ε)) ^ 3 = Sr ^ (3 + 3 * ε) := by
            rw [← Real.rpow_natCast (Sr ^ (1 + ε)) 3, ← Real.rpow_mul hS0R]
            congr 1
            ring
          rw [hpow]
          ring
  set K : ℝ := (C * (3 : ℝ) ^ (3 + 3 * ε) + 1) ^ ((1 : ℝ) / 3) with hKdef
  have hArg : (0 : ℝ) < C * (3 : ℝ) ^ (3 + 3 * ε) + 1 := by positivity
  have hKpos : (0 : ℝ) < K := by
    rw [hKdef]
    positivity
  have hK3 : K ^ 3 = C * (3 : ℝ) ^ (3 + 3 * ε) + 1 := by
    have h1 : K ^ 3 = K ^ (3 : ℝ) := (Real.rpow_natCast K 3).symm
    rw [h1, hKdef, ← Real.rpow_mul hArg.le]
    norm_num
  have hT : (0 : ℝ) ≤ Sr ^ (1 + ε) := Real.rpow_nonneg hS0R _
  have hT3 : (0 : ℝ) < (Sr ^ (1 + ε)) ^ 3 := by
    by_contra hle
    push Not at hle
    have hApos : (0 : ℝ) < C * (3 : ℝ) ^ (3 + 3 * ε) := by positivity
    have hle0 : C * (3 : ℝ) ^ (3 + 3 * ε) * (Sr ^ (1 + ε)) ^ 3 ≤ 0 := by nlinarith
    linarith [hA]
  have hfinal : ((c : ℝ)) ^ 3 < (K * Sr ^ (1 + ε)) ^ 3 := by
    calc ((c : ℝ)) ^ 3 ≤ (C * (3 : ℝ) ^ (3 + 3 * ε)) * (Sr ^ (1 + ε)) ^ 3 := hA
      _ < (C * (3 : ℝ) ^ (3 + 3 * ε) + 1) * (Sr ^ (1 + ε)) ^ 3 := by nlinarith
      _ = (K * Sr ^ (1 + ε)) ^ 3 := by
          rw [mul_pow, hK3]
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hKT : (0 : ℝ) ≤ K * Sr ^ (1 + ε) := mul_nonneg hKpos.le hT
  have hlt : (c : ℝ) < K * Sr ^ (1 + ε) :=
    (pow_lt_pow_iff_left₀ hc0 hKT (by norm_num : (3 : ℕ) ≠ 0)).1 hfinal
  simpa [hSr] using hlt
