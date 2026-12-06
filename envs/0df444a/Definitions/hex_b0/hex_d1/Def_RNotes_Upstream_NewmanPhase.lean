-- Prove2me | Definitions.hex_b0.hex_d1.Def_RNotes_Upstream_NewmanPhase
-- name    : RNotes_Upstream_NewmanPhase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:42:08.196117+00:00
-- url     : https://prove2.me/theorems/b0d1660c-0117-5ea9-bbcf-00adfec503b1
-- title:
--   Lost Notebook formalization support module Upstream.NewmanPhase
-- statement:
--   Support module `RNotes.Upstream.NewmanPhase` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.NewmanPhase of the rnote repository at 10f18208.

import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Definitions.hex_fe.hex_82.Def_RNotes_Upstream_DedekindPhase
import Definitions.hex_57.hex_b8.Def_RNotes_Upstream_DedekindSumJacobi

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The phase congruence behind Newman's eta-quotient criterion

Let `N > 0`, `r : ℕ → ℤ`, and `γ = (a b; c d) ∈ Γ₀(N)` with `c > 0`. For `δ ∣ N` the matrix
`(a, δ b; c/δ, d)` lies in `SL₂(ℤ)` and has Rademacher phase
`φ_δ = (a + d)/(c/δ) - 12 s(d, c/δ)`. Suppose `∑ r_δ = 2k` with `k` even,
`∑ δ r_δ ≡ 0` and `∑ (N/δ) r_δ ≡ 0 (mod 24)`, and `∏ δ^{r_δ}` is the square of a rational.
Then `∑ r_δ φ_δ + 6k ≡ 0 (mod 24)` (`phase_congr`). This is the arithmetic content of the
theorem of Newman and Gordon–Hughes (Ono, *The web of modularity*, Thm. 1.64) with trivial
character.

Proof. Translating `d` by multiples of `c` changes the sum by a multiple of `∑ δ r_δ`, so `d` may
be taken odd and positive. Modulo `3` the closed form `radPhi_modThree` reduces the sum to a
combination of `∑ δ r_δ` and `∑ (N/δ) r_δ`. Modulo `8`, reciprocity and the Jacobi-symbol
congruence give `d φ_δ ≡ δ b - c/δ + 4d + 1 - 2 (c/δ | d)` (`phase_mod_eight`), and the product
of the symbols `(c/δ | d)^{|r_δ|}` is the symbol of a perfect square, hence `1`.
-/

set_option autoImplicit false

namespace RNotes.Upstream.NewmanPhase

open RNotes.Upstream.DedekindSum

/-! ## Auxiliary lemmas -/

/-- An integer that is the square of a rational is the square of an integer. -/
theorem exists_sq_of_ratCast_eq_sq (X : ℤ) (q : ℚ) (h : (X : ℚ) = q ^ 2) :
    ∃ v : ℤ, X = v * v := by
  have hsq : IsSquare (X : ℚ) := ⟨q, by rw [h, sq]⟩
  exact Rat.isSquare_intCast_iff.mp hsq

/-- `x^{|n|} = x^n (x^{n⁻})²` with `n⁻ = max(-n, 0)`. -/
theorem pow_natAbs_eq (x : ℚ) (hx : x ≠ 0) (n : ℤ) :
    x ^ n.natAbs = x ^ n * (x ^ (-n).toNat) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show ((m : ℤ)).natAbs = m by omega, show (-(m : ℤ)).toNat = 0 by omega, zpow_natCast]
    simp
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h.le
    subst hm
    rw [show (-(m : ℤ)).natAbs = m by omega, show (-(-(m : ℤ))).toNat = m by omega, zpow_neg,
      zpow_natCast]
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
    field_simp

/-- `∏ aᶠ⁽ⁱ⁾ = a^{∑ f(i)}` for `a ≠ 0`. -/
theorem prod_zpow_eq {K : Type*} [CommGroupWithZero K] (a : K) (ha : a ≠ 0) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Multiplicativity of the Jacobi symbol in the numerator, over a finite product. -/
theorem prod_jacobiSym_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℤ) (e : ι → ℕ)
    (d : ℕ) : ∏ i ∈ s, jacobiSym (x i) d ^ e i = jacobiSym (∏ i ∈ s, x i ^ e i) d := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, jacobiSym.mul_left, jacobiSym.pow_left, ih]

/-- For signs `J i = ±1`: `∑ r_i J_i ≡ ∑ r_i + (1 - ∏ J_i^{|r_i|}) (mod 4)`, and the product is a
sign. -/
theorem sum_mul_sign_mod_four {ι : Type*} [DecidableEq ι] (s : Finset ι) (J r : ι → ℤ)
    (hJ : ∀ i ∈ s, J i = 1 ∨ J i = -1) :
    (∏ i ∈ s, J i ^ (r i).natAbs = 1 ∨ ∏ i ∈ s, J i ^ (r i).natAbs = -1) ∧
      (∑ i ∈ s, r i * J i) % 4 = (∑ i ∈ s, r i + (1 - ∏ i ∈ s, J i ^ (r i).natAbs)) % 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hP, hS⟩ := ih fun i hi => hJ i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hJa := hJ a (Finset.mem_insert_self a s)
    generalize ∏ i ∈ s, J i ^ (r i).natAbs = P at hP hS ⊢
    generalize ∑ i ∈ s, r i * J i = S at hS ⊢
    generalize ∑ i ∈ s, r i = R at hS ⊢
    rcases Int.even_or_odd (r a) with he | ho
    · have hpow : J a ^ (r a).natAbs = 1 := by
        rcases hJa with h | h <;> rw [h]
        · exact one_pow _
        · exact (Int.natAbs_even.mpr he).neg_one_pow
      rw [hpow, one_mul]
      refine ⟨hP, ?_⟩
      obtain ⟨j, hj⟩ := he
      rcases hJa with h | h <;> rw [h] <;> omega
    · have hpow : J a ^ (r a).natAbs = J a := by
        rcases hJa with h | h <;> rw [h]
        · exact one_pow _
        · exact (Int.natAbs_odd.mpr ho).neg_one_pow
      rw [hpow]
      obtain ⟨j, hj⟩ := ho
      rcases hJa with h | h <;> rcases hP with rfl | rfl <;> rw [h] <;>
        exact ⟨by norm_num, by omega⟩

/-! ## The congruence for one divisor -/

/-- For `C > 0`, odd `d > 0` coprime to `C`, and `a d - B C = 1`:
`d ((a + d)/C - 12 s(d, C)) = B - C + 4d + 1 - 2 (C | d) + 8t` for some integer `t`. -/
theorem phase_mod_eight (C : ℕ) (hC : 0 < C) (d : ℕ) (hd : Odd d) (hcop : Nat.Coprime C d)
    (a B : ℤ) (hdet : a * d - B * C = 1) :
    ∃ t : ℤ, (d : ℚ) * (((a + d : ℤ) : ℚ) / C - 12 * dedekindSum d C) =
      ((B - C + 4 * d + 1 - 2 * jacobiSym C d + 8 * t : ℤ) : ℚ) := by
  have hd0 : 0 < d := hd.pos
  have hrec := dedekindSum_add_dedekindSum d C hd0 hC hcop.symm
  obtain ⟨t, ht⟩ := dedekindSum_jacobiSym_mod_eight C d hd hcop
  refine ⟨t, ?_⟩
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  have hdinv : (d : ℚ) * (d : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hdq
  have hCinv : (C : ℚ) * (C : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hCq
  have hdetq : (a : ℚ) * d - B * C = 1 := by exact_mod_cast hdet
  push_cast
  linear_combination (-12 * (d : ℚ)) * hrec + ht - ((C : ℚ) + (C : ℚ)⁻¹) * hdinv +
    (C : ℚ)⁻¹ * hdetq + (B : ℚ) * hCinv

/-! ## The square class -/

/-- If `∏ δ^{r_δ}` is a rational square and `δ C_δ = c` for every `δ`, then
`∏ C_δ^{|r_δ|}` is the square of an integer. -/
theorem exists_prod_pow_natAbs_eq_sq (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (c : ℕ) (C : ℕ → ℕ)
    (hc : 0 < c) (hC : ∀ δ ∈ N.divisors, δ * C δ = c)
    (hw : ∑ δ ∈ N.divisors, r δ = k * 2)
    (hsq : ∃ s : ℚ, ∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ) = s ^ 2) :
    ∃ v : ℤ, ∏ δ ∈ N.divisors, ((C δ : ℕ) : ℤ) ^ (r δ).natAbs = v * v := by
  obtain ⟨s, hs⟩ := hsq
  have hCne : ∀ δ ∈ N.divisors, ((C δ : ℕ) : ℚ) ≠ 0 := fun δ hδ => by
    have h := hC δ hδ
    have : C δ ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at h
      omega
    exact_mod_cast this
  have hδne : ∀ δ ∈ N.divisors, (δ : ℚ) ≠ 0 := fun δ hδ => by
    exact_mod_cast (Nat.pos_of_mem_divisors hδ).ne'
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, Finset.prod_eq_zero_iff] at hs
    obtain ⟨δ, hδ, h⟩ := hs
    exact zpow_ne_zero _ (hδne δ hδ) h
  have h1 : (∏ δ ∈ N.divisors, ((C δ : ℕ) : ℚ) ^ (r δ)) * s ^ 2 = (c : ℚ) ^ (k * 2) := by
    rw [← hs, ← Finset.prod_mul_distrib, ← hw, ← prod_zpow_eq (c : ℚ) hcq]
    refine Finset.prod_congr rfl fun δ hδ => ?_
    rw [← mul_zpow]
    congr 1
    have h := hC δ hδ
    rw [mul_comm]
    exact_mod_cast h
  have h2 : ∏ δ ∈ N.divisors, ((C δ : ℕ) : ℚ) ^ (r δ) = (c : ℚ) ^ (k * 2) / s ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hs0)]
    exact h1
  apply exists_sq_of_ratCast_eq_sq _
    ((c : ℚ) ^ k / s * ∏ δ ∈ N.divisors, ((C δ : ℕ) : ℚ) ^ ((-r δ).toNat))
  push_cast
  rw [show ∏ δ ∈ N.divisors, ((C δ : ℕ) : ℚ) ^ (r δ).natAbs =
      ∏ δ ∈ N.divisors, (((C δ : ℕ) : ℚ) ^ (r δ) * (((C δ : ℕ) : ℚ) ^ ((-r δ).toNat)) ^ 2) from
      Finset.prod_congr rfl fun δ hδ => pow_natAbs_eq _ (hCne δ hδ) (r δ),
    Finset.prod_mul_distrib, Finset.prod_pow, h2, zpow_mul, zpow_two]
  ring

/-! ## The congruence for odd positive `d` -/

/-- The phase congruence when `d` is odd and positive (and `c = N c₀`). -/
theorem phase_congr_of_odd (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (c₀ : ℕ) (a b : ℤ) (d : ℕ)
    (hN : 0 < N) (hc₀ : 0 < c₀) (hd : Odd d)
    (hdet : a * d - b * ((N * c₀ : ℕ) : ℤ) = 1)
    (hw : ∑ δ ∈ N.divisors, r δ = k * 2) (heven : Even k)
    (hI : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h0 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : ∃ s : ℚ, ∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ) = s ^ 2) :
    ∃ t : ℤ, ∑ δ ∈ N.divisors, (r δ : ℚ) *
        (((a + d : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d (N * c₀ / δ)) +
      6 * k = 24 * t := by
  -- facts about the divisors
  have hdvd : ∀ δ ∈ N.divisors, δ ∣ N := fun δ hδ => Nat.dvd_of_mem_divisors hδ
  have hpos : ∀ δ ∈ N.divisors, 0 < δ := fun δ hδ => Nat.pos_of_mem_divisors hδ
  have hC : ∀ δ ∈ N.divisors, N * c₀ / δ = c₀ * (N / δ) := fun δ hδ => by
    rw [mul_comm N c₀, Nat.mul_div_assoc c₀ (hdvd δ hδ)]
  have hδq : ∀ δ ∈ N.divisors, ((δ : ℕ) : ℤ) * ((N / δ : ℕ) : ℤ) = (N : ℤ) := fun δ hδ => by
    exact_mod_cast Nat.mul_div_cancel' (hdvd δ hδ)
  have hCq : ∀ δ ∈ N.divisors, ((N * c₀ / δ : ℕ) : ℤ) = (c₀ : ℤ) * ((N / δ : ℕ) : ℤ) :=
    fun δ hδ => by rw [hC δ hδ]; push_cast; ring
  have hCpos : ∀ δ ∈ N.divisors, 0 < N * c₀ / δ := fun δ hδ => by
    rw [hC δ hδ]
    exact Nat.mul_pos hc₀ (Nat.div_pos (Nat.le_of_dvd hN (hdvd δ hδ)) (hpos δ hδ))
  have hδC : ∀ δ ∈ N.divisors, δ * (N * c₀ / δ) = N * c₀ := fun δ hδ =>
    Nat.mul_div_cancel' (Dvd.dvd.mul_right (hdvd δ hδ) c₀)
  have hδCZ : ∀ δ ∈ N.divisors,
      ((δ : ℕ) : ℤ) * ((N * c₀ / δ : ℕ) : ℤ) = ((N * c₀ : ℕ) : ℤ) := fun δ hδ => by
    exact_mod_cast hδC δ hδ
  have hcopZ : IsCoprime (d : ℤ) ((N * c₀ : ℕ) : ℤ) := ⟨a, -b, by linear_combination hdet⟩
  have hcopδ : ∀ δ ∈ N.divisors, Nat.Coprime (N * c₀ / δ) d := fun δ hδ => by
    have h1 : IsCoprime (d : ℤ) (((δ : ℕ) : ℤ) * ((N * c₀ / δ : ℕ) : ℤ)) := by
      rw [hδCZ δ hδ]
      exact hcopZ
    exact Nat.isCoprime_iff_coprime.mp h1.of_mul_right_right.symm
  have hdetδ : ∀ δ ∈ N.divisors,
      a * (d : ℤ) - (((δ : ℕ) : ℤ) * b) * ((N * c₀ / δ : ℕ) : ℤ) = 1 := fun δ hδ => by
    linear_combination hdet - b * hδCZ δ hδ
  -- the congruences for each divisor
  have H3 : ∀ δ ∈ N.divisors, ∃ m : ℤ,
      ((a + d : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d (N * c₀ / δ) =
        (((a + d) * ((N * c₀ / δ : ℕ) : ℤ) -
          (((δ : ℕ) : ℤ) * b) * d * (((N * c₀ / δ : ℕ) : ℤ) ^ 2 - 1) + 3 * m : ℤ) : ℚ) :=
    fun δ hδ => radPhi_modThree (N * c₀ / δ) (hCpos δ hδ) a (((δ : ℕ) : ℤ) * b) d (hdetδ δ hδ)
  have H8 : ∀ δ ∈ N.divisors, ∃ t : ℤ,
      (d : ℚ) * (((a + d : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d (N * c₀ / δ)) =
        ((((δ : ℕ) : ℤ) * b - ((N * c₀ / δ : ℕ) : ℤ) + 4 * d + 1 -
          2 * jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d + 8 * t : ℤ) : ℚ) :=
    fun δ hδ => phase_mod_eight (N * c₀ / δ) (hCpos δ hδ) d hd (hcopδ δ hδ) a
      (((δ : ℕ) : ℤ) * b) (hdetδ δ hδ)
  choose! m3 hm3 using H3
  choose! t8 ht8 using H8
  -- the integer value of the phase sum
  have hdy : ∀ δ ∈ N.divisors, (d : ℤ) * ((a + d) * ((N * c₀ / δ : ℕ) : ℤ) -
      (((δ : ℕ) : ℤ) * b) * d * (((N * c₀ / δ : ℕ) : ℤ) ^ 2 - 1) + 3 * m3 δ) =
      ((δ : ℕ) : ℤ) * b - ((N * c₀ / δ : ℕ) : ℤ) + 4 * d + 1 -
        2 * jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d + 8 * t8 δ := fun δ hδ => by
    have h := ht8 δ hδ
    rw [hm3 δ hδ] at h
    exact_mod_cast h
  have hsum : ∑ δ ∈ N.divisors, (r δ : ℚ) *
        (((a + d : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d (N * c₀ / δ)) =
      ((∑ δ ∈ N.divisors, r δ * ((a + d) * ((N * c₀ / δ : ℕ) : ℤ) -
        (((δ : ℕ) : ℤ) * b) * d * (((N * c₀ / δ : ℕ) : ℤ) ^ 2 - 1) + 3 * m3 δ) : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [hm3 δ hδ, Int.cast_mul]
  generalize hY : ∑ δ ∈ N.divisors, r δ * ((a + d) * ((N * c₀ / δ : ℕ) : ℤ) -
    (((δ : ℕ) : ℤ) * b) * d * (((N * c₀ / δ : ℕ) : ℤ) ^ 2 - 1) + 3 * m3 δ) = Y at hsum
  -- the three sums of the hypotheses
  generalize hSI : ∑ δ ∈ N.divisors, ((δ : ℕ) : ℤ) * r δ = SI at hI
  generalize hS0 : ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ = S0 at h0
  generalize hsr : ∑ δ ∈ N.divisors, r δ = R at hw
  -- modulo 3
  have hY3 : Y = (a + d) * c₀ * S0 - b * d * ((N : ℤ) * c₀ * c₀) * S0 + b * d * SI +
      3 * ∑ δ ∈ N.divisors, r δ * m3 δ := by
    rw [← hY, ← hS0, ← hSI]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [hCq δ hδ]
    linear_combination (-(r δ * b * d * (c₀ : ℤ) ^ 2 * ((N / δ : ℕ) : ℤ))) * hδq δ hδ
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := hI
  have h3 : (3 : ℤ) ∣ Y + 6 * k :=
    ⟨(a + d) * c₀ * 8 * u - b * d * ((N : ℤ) * c₀ * c₀) * 8 * u + b * d * 8 * v +
      ∑ δ ∈ N.divisors, r δ * m3 δ + 2 * k, by
      linear_combination hY3 + ((a + d) * c₀ - b * d * ((N : ℤ) * c₀ * c₀)) * hu + b * d * hv⟩
  -- the Jacobi symbols
  have hJpm : ∀ δ ∈ N.divisors, jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d = 1 ∨
      jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d = -1 := fun δ hδ =>
    jacobiSym.eq_one_or_neg_one (by rw [Int.gcd_natCast_natCast]; exact hcopδ δ hδ)
  have hJprod : ∏ δ ∈ N.divisors, jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d ^ (r δ).natAbs = 1 := by
    rw [prod_jacobiSym_pow]
    obtain ⟨w, hw'⟩ := exists_prod_pow_natAbs_eq_sq N r k (N * c₀) (fun δ => N * c₀ / δ)
      (Nat.mul_pos hN hc₀) hδC (by rw [hsr]; exact hw) hsq
    rw [hw', ← sq]
    apply jacobiSym.sq_one'
    have hX : IsCoprime (∏ δ ∈ N.divisors, ((N * c₀ / δ : ℕ) : ℤ) ^ (r δ).natAbs) (d : ℤ) :=
      IsCoprime.prod_left fun δ hδ =>
        (Nat.isCoprime_iff_coprime.mpr (hcopδ δ hδ)).pow_left
    rw [hw'] at hX
    exact Int.isCoprime_iff_gcd_eq_one.mp hX.of_mul_left_left
  have hJsum := (sum_mul_sign_mod_four N.divisors
    (fun δ => jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d) r hJpm).2
  rw [hJprod, hsr] at hJsum
  generalize hSJ : ∑ δ ∈ N.divisors, r δ * jacobiSym ((N * c₀ / δ : ℕ) : ℤ) d = SJ at hJsum
  -- modulo 8
  generalize hT : ∑ δ ∈ N.divisors, r δ * t8 δ = T
  have hdY : (d : ℤ) * Y = b * SI - c₀ * S0 + (4 * d + 1) * R - 2 * SJ + 8 * T := by
    rw [← hY, ← hSI, ← hS0, ← hsr, ← hSJ, ← hT]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have h := hdy δ hδ
    rw [hCq δ hδ] at h ⊢
    linear_combination r δ * h
  obtain ⟨j, hj⟩ := heven
  obtain ⟨e, he⟩ := hd
  obtain ⟨w, hw4⟩ : ∃ w : ℤ, SJ = k * 2 + 4 * w := ⟨(SJ - k * 2) / 4, by omega⟩
  have hde : (d : ℤ) = 2 * e + 1 := by exact_mod_cast he
  have hdW : (d : ℤ) * (Y + 6 * k) =
      8 * (3 * v * b - 3 * u * c₀ + 7 * e * j + 3 * j - w + T) := by
    linear_combination hdY + b * hv - (c₀ : ℤ) * hu + (4 * (d : ℤ) + 1) * hw - 2 * hw4 +
      (14 * (d : ℤ) - 2) * hj + 28 * j * hde
  obtain ⟨f, hf⟩ := Nat.even_mul_succ_self e
  have hfZ : (e : ℤ) * ((e : ℤ) + 1) = f + f := by exact_mod_cast hf
  have h8 : (8 : ℤ) ∣ Y + 6 * k :=
    ⟨(d : ℤ) * (3 * v * b - 3 * u * c₀ + 7 * e * j + 3 * j - w + T) - f * (Y + 6 * k), by
      linear_combination (d : ℤ) * hdW - (Y + 6 * k) * ((d : ℤ) + 2 * e + 1) * hde -
        4 * (Y + 6 * k) * hfZ⟩
  obtain ⟨t, ht⟩ : (24 : ℤ) ∣ Y + 6 * k := by omega
  refine ⟨t, ?_⟩
  rw [hsum]
  exact_mod_cast ht

/-! ## The general congruence -/

/-- **Phase congruence** for `γ = (a b; c d) ∈ Γ₀(N)`, `c > 0`:
`∑_{δ ∣ N} r_δ ((a + d)/(c/δ) - 12 s(d, c/δ)) + 6k ∈ 24 ℤ`. -/
theorem phase_congr (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (c : ℕ) (a b d : ℤ)
    (hN : 0 < N) (hc : 0 < c) (hNc : N ∣ c) (hdet : a * d - b * c = 1)
    (hw : ∑ δ ∈ N.divisors, r δ = k * 2) (heven : Even k)
    (hI : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h0 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : ∃ s : ℚ, ∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ) = s ^ 2) :
    ∃ t : ℤ, ∑ δ ∈ N.divisors, (r δ : ℚ) *
        (((a + d : ℤ) : ℚ) / ((c / δ : ℕ) : ℚ) - 12 * dedekindSum d (c / δ)) +
      6 * k = 24 * t := by
  obtain ⟨c₀, rfl⟩ := hNc
  have hc₀ : 0 < c₀ := Nat.pos_of_mul_pos_left hc
  -- choose a translate `d + c m` that is odd and positive
  have hcZ : (1 : ℤ) ≤ ((N * c₀ : ℕ) : ℤ) := by exact_mod_cast hc
  obtain ⟨m, hmpos, hmodd⟩ : ∃ m : ℤ, 0 < d + (N * c₀ : ℕ) * m ∧ Odd (d + (N * c₀ : ℕ) * m) := by
    have hpos : ∀ m : ℤ, |d| + 1 ≤ m → 0 < d + (N * c₀ : ℕ) * m := fun m hm => by
      have h1 : 0 ≤ |d| := abs_nonneg d
      have h2 : -|d| ≤ d := neg_abs_le d
      nlinarith [mul_nonneg (sub_nonneg.2 hcZ) (show (0 : ℤ) ≤ m by linarith)]
    rcases Int.even_or_odd ((N * c₀ : ℕ) : ℤ) with hce | hco
    · refine ⟨|d| + 1, hpos _ le_rfl, ?_⟩
      have hdodd : Odd d := by
        rcases Int.even_or_odd d with hde | hdo
        · exfalso
          have : Even (a * d - b * ((N * c₀ : ℕ) : ℤ)) :=
            (hde.mul_left a).sub (hce.mul_left b)
          rw [hdet] at this
          exact Int.not_even_one this
        · exact hdo
      exact hdodd.add_even (hce.mul_right _)
    · rcases Int.even_or_odd (d + (N * c₀ : ℕ) * (|d| + 1)) with hev | hod
      · refine ⟨|d| + 1 + 1, hpos _ (by linarith), ?_⟩
        have : d + ((N * c₀ : ℕ) : ℤ) * (|d| + 1 + 1) =
            (d + ((N * c₀ : ℕ) : ℤ) * (|d| + 1)) + ((N * c₀ : ℕ) : ℤ) := by ring
        rw [this]
        exact hev.add_odd hco
      · exact ⟨|d| + 1, hpos _ le_rfl, hod⟩
  set d' : ℤ := d + (N * c₀ : ℕ) * m with hd'
  set d₀ : ℕ := d'.toNat with hd₀
  have hd₀Z : (d₀ : ℤ) = d' := Int.toNat_of_nonneg hmpos.le
  have hd₀odd : Odd d₀ := by
    rw [Nat.odd_iff]
    have h := Int.odd_iff.mp hmodd
    omega
  have hdet' : a * (d₀ : ℤ) - (b + a * m) * ((N * c₀ : ℕ) : ℤ) = 1 := by
    rw [hd₀Z, hd']
    linear_combination hdet
  obtain ⟨t, ht⟩ := phase_congr_of_odd N r k c₀ a (b + a * m) d₀ hN hc₀ hd₀odd hdet' hw heven
    hI h0 hsq
  obtain ⟨v, hv⟩ := hI
  -- compare the two phase sums
  have hterm : ∀ δ ∈ N.divisors,
      ((a + d : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d (N * c₀ / δ) =
        (((a + d₀ : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d₀ (N * c₀ / δ)) -
          (δ : ℚ) * m := fun δ hδ => by
    have hδN : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hδC : δ * (N * c₀ / δ) = N * c₀ := Nat.mul_div_cancel' (Dvd.dvd.mul_right hδN c₀)
    have hCne : ((N * c₀ / δ : ℕ) : ℚ) ≠ 0 := by
      intro h0'
      have : N * c₀ / δ = 0 := by exact_mod_cast h0'
      rw [this, mul_zero] at hδC
      exact (Nat.mul_pos hN hc₀).ne' hδC.symm
    have hdd : d = (d₀ : ℤ) + (-((δ : ℤ) * m)) * ((N * c₀ / δ : ℕ) : ℤ) := by
      have : ((δ : ℕ) : ℤ) * ((N * c₀ / δ : ℕ) : ℤ) = ((N * c₀ : ℕ) : ℤ) := by exact_mod_cast hδC
      rw [hd₀Z, hd']
      linear_combination m * this
    have hs : dedekindSum d (N * c₀ / δ) = dedekindSum d₀ (N * c₀ / δ) := by
      rw [hdd, dedekindSum_add_mul]
    have hδCq : (δ : ℚ) * ((N * c₀ / δ : ℕ) : ℚ) = ((N * c₀ : ℕ) : ℚ) := by exact_mod_cast hδC
    have hdq : (d : ℚ) = (d₀ : ℚ) - (δ : ℚ) * m * ((N * c₀ / δ : ℕ) : ℚ) := by
      have := congrArg (fun x : ℤ => (x : ℚ)) hdd
      simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast] at this
      linear_combination this
    rw [hs]
    push_cast
    rw [hdq]
    field_simp
    ring
  refine ⟨t - m * v, ?_⟩
  rw [Finset.sum_congr rfl fun δ hδ => by rw [hterm δ hδ]]
  have hsplit : ∑ δ ∈ N.divisors, (r δ : ℚ) *
      ((((a + d₀ : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d₀ (N * c₀ / δ)) -
        (δ : ℚ) * m) =
      ∑ δ ∈ N.divisors, (r δ : ℚ) *
        (((a + d₀ : ℤ) : ℚ) / ((N * c₀ / δ : ℕ) : ℚ) - 12 * dedekindSum d₀ (N * c₀ / δ)) -
      (m : ℚ) * ((∑ δ ∈ N.divisors, (δ : ℤ) * r δ : ℤ) : ℚ) := by
    rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    push_cast
    ring
  rw [hsplit, hv]
  push_cast
  push_cast at ht
  linear_combination ht

end RNotes.Upstream.NewmanPhase


