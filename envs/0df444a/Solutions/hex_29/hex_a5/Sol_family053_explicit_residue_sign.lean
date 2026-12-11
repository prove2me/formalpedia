-- Prove2me | solution 1 for family053_explicit_residue_sign
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T12:41:25.65708+00:00
-- url     : https://prove2.me/submissions/0d21b76c-1c40-450c-b049-d076b8c30416

import Mathlib

/- SPDX-License-Identifier: MIT -/

/-!
Exact coefficient formulas for the two finite poles of the Family 053
one-form. The manuscript's change of variable and geometric interpretation
are documented in the original written audit.
-/

namespace Family053

open scoped BigOperators

abbrev t (chi : ℕ) := 25*chi-1
abbrev n (chi : ℕ) := 27*chi-5
abbrev m (chi : ℕ) := 24*chi

/-- The zero-pole coefficient of the contribution from the monomial v^i. -/
def zeroTerm (n m i : ℕ) : ℕ :=
  if i ≤ n then ((n-i)+(m-1)).choose (n-i) else 0

/-- The coefficient at v=1 after translating a single monomial. -/
def oneTerm (n m i : ℕ) : ℤ :=
  if i ≤ n then
    (-1:ℤ)^(m-1) * (((n-i)+(m-1)).choose (m-1):ℤ)
  else
    ((i-(n+1)).choose (m-1):ℤ)

/-- When the degree makes the residue at infinity vanish, the two finite
contributions cancel monomial by monomial. -/
theorem oneTerm_eq_neg {n m i : ℕ} (hm : 0 < m) (he : Even m) (hi : i < n+m) :
    oneTerm n m i = -(zeroTerm n m i:ℤ) := by
  have sign : (-1:ℤ)^(m-1) = -1 := by
    obtain ⟨a, ha⟩ := he
    have hexp : m-1 = 2*(a-1)+1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  by_cases h : i ≤ n
  · have hchoose : ((n-i)+(m-1)).choose (m-1) = ((n-i)+(m-1)).choose (n-i) := by
      have hsym := Nat.choose_symm (by omega : n-i ≤ (n-i)+(m-1))
      simpa only [show (n-i)+(m-1)-(n-i)=m-1 by omega] using hsym
    simp only [oneTerm, zeroTerm, if_pos h, sign, hchoose, neg_one_mul]
  · have hsmall : i-(n+1) < m-1 := by omega
    simp only [oneTerm, zeroTerm, if_neg h, Nat.choose_eq_zero_of_lt hsmall,
      Nat.cast_zero, neg_zero]

def residueZero (t n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t+1), if 2*j ≤ n then t.choose j * ((n-2*j)+(m-1)).choose (n-2*j) else 0

def residueOne (t n m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t+1), (t.choose j:ℤ) * oneTerm n m (2*j)

lemma residueZero_unfold (t n m : ℕ) :
    residueZero t n m = ∑ j ∈ Finset.range (t+1), t.choose j * zeroTerm n m (2*j) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 2*j ≤ n
  all_goals simp [zeroTerm, h]

theorem residueOne_eq_neg {t n m : ℕ} (hm : 0 < m) (he : Even m) (hdegree : 2*t < n+m) :
    residueOne t n m = -(residueZero t n m:ℤ) := by
  rw [residueZero_unfold]
  push_cast
  rw [← Finset.sum_neg_distrib]
  unfold residueOne
  apply Finset.sum_congr rfl
  intro j hj
  have ht : j ≤ t := Finset.mem_range_succ_iff.mp hj
  rw [oneTerm_eq_neg hm he (by omega : 2*j < n+m)]
  ring

theorem explicitZero (t n m : ℕ) (ht : n/2 ≤ t) :
    residueZero t n m =
      ∑ j ∈ Finset.range (n/2+1), t.choose j * ((n-2*j)+(m-1)).choose (n-2*j) := by
  unfold residueZero
  calc
    _ = ∑ j ∈ Finset.range (n/2+1), if 2*j ≤ n then t.choose j * ((n-2*j)+(m-1)).choose (n-2*j) else 0 := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro j _ hj
        have h : ¬ 2*j ≤ n := by
          have hn : ¬ j < n/2+1 := fun e => hj (Finset.mem_range.mpr e)
          omega
        simp [h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : 2*j ≤ n := by
        have hi := Finset.mem_range.mp hj
        omega
      simp only [if_pos h]

theorem residueZero_lower (t n m : ℕ) :
    (n+(m-1)).choose n ≤ residueZero t n m := by
  rw [residueZero_unfold]
  calc
    _ = t.choose 0 * zeroTerm n m (2*0) := by simp [zeroTerm]
    _ ≤ _ := Finset.single_le_sum
      (f := fun j => t.choose j * zeroTerm n m (2*j))
      (fun _ _ => Nat.zero_le _)
      (show 0 ∈ Finset.range (t+1) from Finset.mem_range.mpr (by omega))

/-- The symmetric numerator gives the same binomial expansion at infinity,
with a sign from changing coordinate and degree 3-chi. -/
def residueInfinity (chi : ℕ) : ℤ :=
  if chi ≤ 3 then -(residueZero (t chi) (3-chi) (m chi):ℤ) else 0

def scalar (chi : ℕ) : ℚ :=
  (residueOne (t chi) (n chi) (m chi):ℚ) /
    ((2:ℚ)^chi * 6^(t chi) * ((t chi).factorial:ℚ))

lemma zero_lower_for_chi {chi : ℕ} (hc : 1 ≤ chi) :
    (51*chi-6).choose (27*chi-5) ≤ residueZero (t chi) (n chi) (m chi) := by
  simpa only [n, m, show 27*chi-5+(24*chi-1)=51*chi-6 by omega]
    using residueZero_lower (t chi) (n chi) (m chi)

lemma zero_positive_for_chi {chi : ℕ} (hc : 1 ≤ chi) :
    0 < residueZero (t chi) (n chi) (m chi) :=
  lt_of_lt_of_le (Nat.choose_pos (by omega)) (zero_lower_for_chi hc)

theorem residueInfinity_small :
    residueInfinity 1 = -324 ∧ residueInfinity 2 = -48 ∧ residueInfinity 3 = -1 := by
  simp only [residueInfinity, t, m, residueZero, Nat.choose_eq_fast_choose]
  decide +kernel

theorem residueInfinity_cutoff {chi : ℕ} (hc : 1 ≤ chi) :
    residueInfinity chi = 0 ↔ 4 ≤ chi := by
  constructor
  · intro hz
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := residueInfinity_small
    interval_cases chi <;> omega
  · intro h
    simp [residueInfinity, show ¬ (chi ≤ 3) by omega]

theorem sign_at_one {chi : ℕ} (hc : 4 ≤ chi) :
    residueOne (t chi) (n chi) (m chi) = -(residueZero (t chi) (n chi) (m chi):ℤ) ∧
      scalar chi = -(residueZero (t chi) (n chi) (m chi):ℚ) /
        ((2:ℚ)^chi * 6^(t chi) * ((t chi).factorial:ℚ)) ∧
      scalar chi < 0 := by
  have h := residueOne_eq_neg (by unfold m; omega : 0 < m chi)
    (show Even (m chi) from ⟨12*chi, by unfold m; omega⟩)
    (by unfold t n m; omega : 2*t chi < n chi+m chi)
  have hr : 0 < (residueZero (t chi) (n chi) (m chi):ℚ) := by
    exact_mod_cast zero_positive_for_chi (show 1 ≤ chi by omega)
  have hc' : scalar chi = -(residueZero (t chi) (n chi) (m chi):ℚ) /
      ((2:ℚ)^chi * 6^(t chi) * ((t chi).factorial:ℚ)) := by
    simp only [scalar, h, Int.cast_neg, Int.cast_natCast]
  exact ⟨h,hc', by rw [hc']; exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) (by positivity)⟩

set_option maxRecDepth 16384 in
private theorem finite_small_sum (chi : ℕ) (hc : 1 ≤ chi) (hu : chi ≤ 3) :
    (residueZero (t chi) (n chi) (m chi):ℤ) +
      residueOne (t chi) (n chi) (m chi) + residueInfinity chi = 0 := by
  interval_cases chi <;>
    simp only [residueInfinity, residueZero, residueOne, oneTerm, t, n, m,
      Nat.choose_eq_fast_choose] <;> decide +kernel

theorem sum_residues (chi : ℕ) (hc : 1 ≤ chi) :
    (residueZero (t chi) (n chi) (m chi):ℤ) +
      residueOne (t chi) (n chi) (m chi) + residueInfinity chi = 0 := by
  by_cases h : 4 ≤ chi
  · rw [(sign_at_one h).1, (residueInfinity_cutoff hc).2 h]
    abel
  · exact finite_small_sum chi hc (by omega)

set_option maxRecDepth 16384 in
private theorem finite_small_sign (chi : ℕ) (hc : 1 ≤ chi) (hu : chi ≤ 3) :
    residueOne (t chi) (n chi) (m chi) < 0 := by
  interval_cases chi <;>
    simp only [residueOne, oneTerm, t, n, m, Nat.choose_eq_fast_choose] <;> decide +kernel

theorem scalar_negative (chi : ℕ) (hc : 1 ≤ chi) : scalar chi < 0 := by
  by_cases h : 4 ≤ chi
  · exact (sign_at_one h).2.2
  · have hn : (residueOne (t chi) (n chi) (m chi):ℚ) < 0 := by
      exact_mod_cast finite_small_sign chi hc (show chi ≤ 3 by omega)
    exact div_neg_of_neg_of_pos hn (by positivity)

#print axioms sum_residues
#print axioms scalar_negative

#print axioms explicitZero
#print axioms residueInfinity_cutoff
#print axioms sign_at_one

end Family053
/- SPDX-License-Identifier: MIT -/

namespace Family053

open scoped BigOperators

/-- Exact binomial formulas for the finite residues, the infinity cutoff and
the negative normalized scalar after the source's change of variable. -/
theorem family053_explicit_residue_sign (chi : ℕ) (hc : 1 ≤ chi) :
    let t := 25*chi-1
    let n := 27*chi-5
    let m := 24*chi
    let r₀ (d : ℕ) : ℕ :=
      ∑ j ∈ Finset.range (t+1),
        if 2*j ≤ d then t.choose j * ((d-2*j)+(m-1)).choose (d-2*j) else 0
    let r₁ : ℤ :=
      ∑ j ∈ Finset.range (t+1), (t.choose j:ℤ) *
        (if 2*j ≤ n then (-1:ℤ)^(m-1) * (((n-2*j)+(m-1)).choose (m-1):ℤ)
          else ((2*j-(n+1)).choose (m-1):ℤ))
    let atInfinity : ℤ := if chi ≤ 3 then -(r₀ (3-chi):ℤ) else 0
    let denominator := (2:ℚ)^chi * 6^t * (t.factorial:ℚ)
    r₀ n =
      (∑ j ∈ Finset.range (n/2+1), t.choose j * ((n-2*j)+(m-1)).choose (n-2*j)) ∧
    (51*chi-6).choose n ≤ r₀ n ∧
    0 < r₀ n ∧
    (atInfinity = 0 ↔ 4 ≤ chi) ∧
    ((r₀ n:ℤ) + r₁ + atInfinity = 0) ∧
    (r₁:ℚ) / denominator < 0 ∧
    (4 ≤ chi → r₁ = -(r₀ n:ℤ) ∧ (r₁:ℚ) / denominator = -(r₀ n:ℚ) / denominator) := by
  refine ⟨explicitZero _ _ _ (by omega), zero_lower_for_chi hc, zero_positive_for_chi hc,
    residueInfinity_cutoff hc, sum_residues chi hc, scalar_negative chi hc, ?_⟩
  intro h
  exact ⟨(sign_at_one h).1, (sign_at_one h).2.1⟩

#print axioms family053_explicit_residue_sign

end Family053

open scoped BigOperators

theorem solution (chi : ℕ) (hc : 1 ≤ chi) :
    let t := 25*chi-1
    let n := 27*chi-5
    let m := 24*chi
    let r₀ (d : ℕ) : ℕ :=
      ∑ j ∈ Finset.range (t+1),
        if 2*j ≤ d then t.choose j * ((d-2*j)+(m-1)).choose (d-2*j) else 0
    let r₁ : ℤ :=
      ∑ j ∈ Finset.range (t+1), (t.choose j:ℤ) *
        (if 2*j ≤ n then (-1:ℤ)^(m-1) * (((n-2*j)+(m-1)).choose (m-1):ℤ)
          else ((2*j-(n+1)).choose (m-1):ℤ))
    let atInfinity : ℤ := if chi ≤ 3 then -(r₀ (3-chi):ℤ) else 0
    let denominator := (2:ℚ)^chi * 6^t * (t.factorial:ℚ)
    r₀ n =
      (∑ j ∈ Finset.range (n/2+1), t.choose j * ((n-2*j)+(m-1)).choose (n-2*j)) ∧
    (51*chi-6).choose n ≤ r₀ n ∧
    0 < r₀ n ∧
    (atInfinity = 0 ↔ 4 ≤ chi) ∧
    ((r₀ n:ℤ) + r₁ + atInfinity = 0) ∧
    (r₁:ℚ) / denominator < 0 ∧
    (4 ≤ chi → r₁ = -(r₀ n:ℤ) ∧ (r₁:ℚ) / denominator = -(r₀ n:ℚ) / denominator) := Family053.family053_explicit_residue_sign chi hc
