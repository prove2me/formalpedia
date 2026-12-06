-- Prove2me | Definitions.hex_ee.hex_07.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusBounds
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_RadiusBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:53:21.128378+00:00
-- url     : https://prove2.me/theorems/ee072298-c418-552a-9e50-9546c83b7b99
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_RadiusBounds
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_RadiusBounds` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_RadiusBounds of the rnote repository at 10f18208.

import Definitions.hex_1f.hex_37.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: uniform bounds on the Cauchy triangle

Pointwise convergence of the four Cauchy corrections does not justify a
limit of their growing finite sums.  This module supplies the missing
two-index control.  Its algebraic core reverses each inverse-parameter
polynomial on the triangle `n ≤ N`; the apparent triangular power then
becomes an ordinary shifted finite q-Pochhammer product.  Consequently all
corrections are products of uniformly bounded shifted prefixes and their
reciprocals.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open Chapter02.LimitingSearsThomae

/-! ## Reversal of the inverse-parameter polynomial -/

/-- On the Cauchy triangle `n ≤ N`, reversing the factors of the polynomial
`∏_{k<n}(cQᴺ-Qᵏ)` isolates its signed triangular monomial.  The residual
product is the shifted prefix `(cQ^(N+1-n);Q)_n`.  This identity is the
finite algebra behind every uniform correction bound below. -/
theorem inverseParameterDeformation_const_mul_qpow
    (Q c : ℂ) (N n : ℕ) (hn : n ≤ N) :
    inverseParameterDeformation Q (c * Q ^ N) n =
      (-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
        Upstream.finiteQPoch (c * Q ^ (N + 1 - n)) Q n := by
  induction n with
  | zero => simp [inverseParameterDeformation]
  | succ n ih =>
      have hnN : n ≤ N := le_trans (Nat.le_succ n) hn
      have hindex : N + 1 - (n + 1) = N - n := by omega
      have hfactor :
          c * Q ^ N - Q ^ n =
            (-Q ^ n) * (1 - c * Q ^ (N - n)) := by
        have hp : Q ^ N = Q ^ (N - n) * Q ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hnN]
        rw [hp]
        ring
      have hshift :
          (c * Q ^ (N - n)) * Q = c * Q ^ (N + 1 - n) := by
        have hs : N - n + 1 = N + 1 - n := by omega
        calc
          (c * Q ^ (N - n)) * Q = c * (Q ^ (N - n) * Q) := by ring
          _ = c * Q ^ (N - n + 1) := by rw [pow_succ]
          _ = c * Q ^ (N + 1 - n) := by rw [hs]
      have hfinite :
          Upstream.finiteQPoch (c * Q ^ (N - n)) Q (n + 1) =
            (1 - c * Q ^ (N - n)) *
              Upstream.finiteQPoch (c * Q ^ (N + 1 - n)) Q n := by
        rw [Upstream.finiteQPoch_succ]
        have hp := finiteQPoch_parameter_shift
          (c * Q ^ (N - n)) Q n
        rw [hshift] at hp
        calc
          Upstream.finiteQPoch (c * Q ^ (N - n)) Q n *
                (1 - c * Q ^ (N - n) * Q ^ n) =
              (1 - c * Q ^ (N - n) * Q ^ n) *
                Upstream.finiteQPoch (c * Q ^ (N - n)) Q n := by ring
          _ = (1 - c * Q ^ (N - n)) *
                Upstream.finiteQPoch (c * Q ^ (N + 1 - n)) Q n := hp.symm
      rw [inverseParameterDeformation_succ, ih hnN, hfactor,
        RNotes.choose_two_succ, pow_add, pow_succ, hindex, hfinite]
      ring

/-! ## Uniform bounds for shifted finite products -/

/-- A nonzero analytic q-Pochhammer product forces each of its finite
prefixes to be nonzero.  This is the exact direction needed to feed the
shifted-denominator bound from q-Gauss. -/
theorem finiteQPoch_ne_zero_of_infinity_ne_zero
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch x Q n ≠ 0 := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift x Q hQ n
  intro hzero
  apply hinfinity
  rw [hsplit, hzero, zero_mul]

/-- Reciprocals of all shifted prefixes `(xQᴺ;Q)_n` have one norm bound.
The proof packages analytic nonvanishing into q-Gauss's prefix-splitting
estimate, so no factorwise lower-bound argument is repeated here. -/
theorem exists_shiftedFinitePoch_inv_norm_bound
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖(Upstream.finiteQPoch (x * Q ^ N) Q n)⁻¹‖ ≤ C := by
  have hfinite : Chapter01.QGauss.DenominatorAdmissible x Q :=
    fun n => finiteQPoch_ne_zero_of_infinity_ne_zero x Q hQ hinfinity n
  exact Chapter01.QGauss.exists_shiftedDenominator_inv_norm_bound
    x Q hQ hfinite

/-! ## Shifted-prefix form of the four corrections -/

/-- The positive left correction is a quotient of three shifted prefixes.
The triangular monomial in the inverse-parameter polynomial cancels exactly;
this stronger identity, rather than pointwise convergence, yields a bound
uniform in both `N` and `n`. -/
theorem cauchyLeftPositiveCorrection_zero_eq_shifted
    (a q : ℂ) (N n : ℕ) (hn : n ≤ N) (hq : q ≠ 0)
    (hden : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n ≠ 0) :
    cauchyLeftPositiveCorrection a q 0 N n =
      Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) n *
          Upstream.finiteQPoch
            ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n /
        Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have htri : (-1 : ℂ) ^ n * Q ^ Nat.choose n 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hQ0)
  have hdeform := inverseParameterDeformation_const_mul_qpow
    Q 1 N n hn
  have hdeform' :
      inverseParameterDeformation Q (Q ^ N) n =
        (-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
          Upstream.finiteQPoch (Q ^ (N + 1 - n)) Q n := by
    simpa using hdeform
  have hshift : Q ^ (N + 1 - n) = Q * Q ^ (N - n) := by
    have hs : N + 1 - n = N - n + 1 := by omega
    rw [hs, pow_succ']
  have hsucc : Q ^ (N + 1) = Q * Q ^ N := by
    rw [pow_succ']
  unfold cauchyLeftPositiveCorrection
  dsimp only
  simp only [mul_zero, zero_mul, zero_div]
  rw [hdeform', inverseParameterDeformation_at_zero, hshift, hsucc]
  dsimp [Q] at hden ⊢
  field_simp [htri, hden]

/-- The reflected left correction has the same shifted-prefix structure.
After reversal, its two deformation polynomials differ only by the even and
odd starting parameters `Q` and `q`; their triangular monomials cancel. -/
theorem cauchyLeftNegativeCorrection_zero_eq_shifted
    (a q : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0)
    (hdenQ : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m ≠ 0)
    (hdenq : Upstream.finiteQPoch
      (q * (q ^ 2) ^ (N - m)) (q ^ 2) m ≠ 0) :
    cauchyLeftNegativeCorrection a q 0 N m =
      Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m /
        (Upstream.finiteQPoch
            ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m *
          Upstream.finiteQPoch
            (q * (q ^ 2) ^ (N - m)) (q ^ 2) m) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have htri : (-1 : ℂ) ^ m * Q ^ Nat.choose m 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hQ0)
  have hnum := inverseParameterDeformation_const_mul_qpow
    Q 1 N m hm
  have hden := inverseParameterDeformation_const_mul_qpow
    Q (1 / q) N m hm
  have hnum' :
      inverseParameterDeformation Q (Q ^ N) m =
        (-1 : ℂ) ^ m * Q ^ Nat.choose m 2 *
          Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m := by
    have hs : Q ^ (N + 1 - m) = Q * Q ^ (N - m) := by
      have hi : N + 1 - m = N - m + 1 := by omega
      rw [hi, pow_succ']
    simpa [hs] using hnum
  have hden' :
      inverseParameterDeformation Q (Q ^ N / q) m =
        (-1 : ℂ) ^ m * Q ^ Nat.choose m 2 *
          Upstream.finiteQPoch (q * Q ^ (N - m)) Q m := by
    have hparam :
        (1 / q) * Q ^ (N + 1 - m) = q * Q ^ (N - m) := by
      have hi : N + 1 - m = N - m + 1 := by omega
      rw [hi, pow_succ']
      dsimp [Q]
      field_simp [hq]
    have horbit : Q ^ N / q = (1 / q) * Q ^ N := by
      rw [div_eq_mul_inv, one_div]
      ring
    rw [horbit, hden, hparam]
  have hsucc : Q ^ (N + 1) = Q * Q ^ N := by rw [pow_succ']
  unfold cauchyLeftNegativeCorrection
  dsimp only
  simp only [mul_zero, zero_mul]
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q m = 1 := by
    simp [Upstream.finiteQPoch]
  rw [hzero, one_mul, hnum', hden', hsucc]
  dsimp [Q] at hdenQ hdenq ⊢
  field_simp [htri, hdenQ, hdenq]

/-- On the positive very-well-poised side, both reversed deformation
polynomials contribute the same triangular monomial.  After canceling its
square, the correction is a quotient of four shifted prefixes with starting
parameters `Q/A`, `Q`, `Q`, and `AQ`, where `A=a²`. -/
theorem cauchyRightPositiveCorrection_eq_shifted
    (a q : ℂ) (N n : ℕ) (hn : n ≤ N) (hq : q ≠ 0)
    (hdenQ : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n ≠ 0) :
    cauchyRightPositiveCorrection a q N n =
      (Upstream.finiteQPoch
          ((q ^ 2 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n *
        Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n) /
      (Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n *
        Upstream.finiteQPoch
          ((a ^ 2 * q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have htri : Q ^ (2 * Nat.choose n 2) ≠ 0 := pow_ne_zero _ hQ0
  have hfirst := inverseParameterDeformation_const_mul_qpow
    Q (1 / A) N n hn
  have hsecond := inverseParameterDeformation_const_mul_qpow
    Q 1 N n hn
  have hstart (c : ℂ) :
      c * Q ^ (N + 1 - n) = (c * Q) * Q ^ (N - n) := by
    have hi : N + 1 - n = N - n + 1 := by omega
    rw [hi, pow_succ']
    ring
  have hfirst' :
      inverseParameterDeformation Q (Q ^ N / A) n =
        (-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
          Upstream.finiteQPoch ((Q / A) * Q ^ (N - n)) Q n := by
    have horbit : Q ^ N / A = (1 / A) * Q ^ N := by
      rw [div_eq_mul_inv, one_div]
      ring
    rw [horbit, hfirst, hstart]
    congr 3
    simp only [one_mul, div_eq_mul_inv]
    ring
  have hsecond' :
      inverseParameterDeformation Q (Q ^ N) n =
        (-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
          Upstream.finiteQPoch (Q * Q ^ (N - n)) Q n := by
    simpa [hstart] using hsecond
  have hsucc : Q ^ (N + 1) = Q * Q ^ N := by rw [pow_succ']
  unfold cauchyRightPositiveCorrection
  dsimp only
  rw [hfirst', hsecond', hsucc]
  have hsquare :
      ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2) *
          ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2) =
        Q ^ (2 * Nat.choose n 2) := by
    calc
      _ = ((-1 : ℂ) * (-1)) ^ n *
          Q ^ (Nat.choose n 2 + Nat.choose n 2) := by
            rw [mul_pow, pow_add]
            ring
      _ = Q ^ (2 * Nat.choose n 2) := by
        norm_num
        congr 1
        omega
  rw [show
      ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
          Upstream.finiteQPoch ((Q / A) * Q ^ (N - n)) Q n) *
        ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2 *
          Upstream.finiteQPoch (Q * Q ^ (N - n)) Q n) =
      (((-1 : ℂ) ^ n * Q ^ Nat.choose n 2) *
        ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2)) *
        (Upstream.finiteQPoch ((Q / A) * Q ^ (N - n)) Q n *
          Upstream.finiteQPoch (Q * Q ^ (N - n)) Q n) by ring,
    hsquare]
  dsimp [Q, A] at hdenQ ⊢
  field_simp [htri, hdenQ]

/-- The reflected very-well-poised correction has the companion four-prefix
formula.  The numerator starts at `Q` and `AQ`, while reflection exchanges
the second denominator start for `Q/A`. -/
theorem cauchyRightNegativeCorrection_eq_shifted
    (a q : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0)
    (hdenQ : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m ≠ 0) :
    cauchyRightNegativeCorrection a q N m =
      (Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m *
        Upstream.finiteQPoch
          ((a ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m) /
      (Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m *
        Upstream.finiteQPoch
          ((q ^ 2 / a ^ 2) * (q ^ 2) ^ N) (q ^ 2) m) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have htri : Q ^ (2 * Nat.choose m 2) ≠ 0 := pow_ne_zero _ hQ0
  have hfirst := inverseParameterDeformation_const_mul_qpow Q 1 N m hm
  have hsecond := inverseParameterDeformation_const_mul_qpow Q A N m hm
  have hstart (c : ℂ) :
      c * Q ^ (N + 1 - m) = (c * Q) * Q ^ (N - m) := by
    have hi : N + 1 - m = N - m + 1 := by omega
    rw [hi, pow_succ']
    ring
  have hfirst' :
      inverseParameterDeformation Q (Q ^ N) m =
        (-1 : ℂ) ^ m * Q ^ Nat.choose m 2 *
          Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m := by
    simpa [hstart] using hfirst
  have hsecond' :
      inverseParameterDeformation Q (A * Q ^ N) m =
        (-1 : ℂ) ^ m * Q ^ Nat.choose m 2 *
          Upstream.finiteQPoch ((A * Q) * Q ^ (N - m)) Q m := by
    simpa [hstart] using hsecond
  have hsucc : Q ^ (N + 1) = Q * Q ^ N := by rw [pow_succ']
  unfold cauchyRightNegativeCorrection
  dsimp only
  rw [hfirst', hsecond', hsucc]
  have hsquare :
      ((-1 : ℂ) ^ m * Q ^ Nat.choose m 2) *
          ((-1 : ℂ) ^ m * Q ^ Nat.choose m 2) =
        Q ^ (2 * Nat.choose m 2) := by
    calc
      _ = ((-1 : ℂ) * (-1)) ^ m *
          Q ^ (Nat.choose m 2 + Nat.choose m 2) := by
            rw [mul_pow, pow_add]
            ring
      _ = Q ^ (2 * Nat.choose m 2) := by
        norm_num
        congr 1
        omega
  rw [show
      ((-1 : ℂ) ^ m * Q ^ Nat.choose m 2 *
          Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m) *
        ((-1 : ℂ) ^ m * Q ^ Nat.choose m 2 *
          Upstream.finiteQPoch ((A * Q) * Q ^ (N - m)) Q m) =
      (((-1 : ℂ) ^ m * Q ^ Nat.choose m 2) *
        ((-1 : ℂ) ^ m * Q ^ Nat.choose m 2)) *
        (Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m *
          Upstream.finiteQPoch ((A * Q) * Q ^ (N - m)) Q m) by ring,
    hsquare]
  dsimp [Q, A] at hdenQ ⊢
  field_simp [htri, hdenQ]

/-! ## Uniform correction bounds -/

/-- The positive left correction is uniformly bounded on the entire Cauchy
triangle.  Its shifted-prefix form has two numerator families with bounded
norm and one reciprocal denominator family controlled by the nonzero Euler
product `(Q;Q)_∞`, where `Q=q²`. -/
theorem exists_cauchyLeftPositiveCorrection_zero_norm_bound
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, n ≤ N →
      ‖cauchyLeftPositiveCorrection a q 0 N n‖ ≤ C := by
  let Q : ℂ := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_shiftedFinitePoch_norm_bound q Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_norm_bound Q Q hQ
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound Q Q hQ
      (eulerPochhammerInfinity_ne_zero Q hQ)
  refine ⟨C₁ * C₂ * C₃,
    mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0, ?_⟩
  intro N n hn
  have hfinite : Chapter01.QGauss.DenominatorAdmissible Q Q :=
    fun k => finiteQPoch_ne_zero_of_infinity_ne_zero Q Q hQ
      (eulerPochhammerInfinity_ne_zero Q hQ) k
  have hden := Chapter01.QGauss.denominatorAdmissible_shift_pow
    Q Q hfinite N n
  rw [cauchyLeftPositiveCorrection_zero_eq_shifted
    a q N n hn hq (by simpa [Q] using hden)]
  rw [div_eq_mul_inv, norm_mul, norm_mul]
  exact mul_le_mul
    (mul_le_mul (hC₁ N n) (hC₂ (N - n) n)
      (norm_nonneg _) hC₁0)
    (hC₃ N n) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0)

/-- The negative left correction is uniformly bounded on `m ≤ N`.  The
reversed numerator is a shifted `Q`-prefix, while the two denominator
families are shifted `Q`- and `q`-prefixes.  Both analytic products are
nonzero solely from `‖q‖<1`. -/
theorem exists_cauchyLeftNegativeCorrection_zero_norm_bound
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, m ≤ N →
      ‖cauchyLeftNegativeCorrection a q 0 N m‖ ≤ C := by
  let Q : ℂ := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hqinf : qPochhammerInfinity q Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q Q hqn hQ
  have hQinf : qPochhammerInfinity Q Q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero Q hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_shiftedFinitePoch_norm_bound Q Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound Q Q hQ hQinf
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound q Q hQ hqinf
  refine ⟨C₁ * C₂ * C₃,
    mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0, ?_⟩
  intro N m hm
  have hfiniteQ : Chapter01.QGauss.DenominatorAdmissible Q Q :=
    fun k => finiteQPoch_ne_zero_of_infinity_ne_zero Q Q hQ hQinf k
  have hfiniteq : Chapter01.QGauss.DenominatorAdmissible q Q :=
    fun k => finiteQPoch_ne_zero_of_infinity_ne_zero q Q hQ hqinf k
  have hdenQ := Chapter01.QGauss.denominatorAdmissible_shift_pow
    Q Q hfiniteQ N m
  have hdenq := Chapter01.QGauss.denominatorAdmissible_shift_pow
    q Q hfiniteq (N - m) m
  rw [cauchyLeftNegativeCorrection_zero_eq_shifted
    a q N m hm hq (by simpa [Q] using hdenQ)
      (by simpa [Q] using hdenq)]
  rw [div_eq_mul_inv, mul_inv_rev]
  simp only [norm_mul]
  calc
    ‖Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m‖ *
          (‖(Upstream.finiteQPoch (q * Q ^ (N - m)) Q m)⁻¹‖ *
            ‖(Upstream.finiteQPoch (Q * Q ^ N) Q m)⁻¹‖) =
        (‖Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m‖ *
            ‖(Upstream.finiteQPoch (Q * Q ^ N) Q m)⁻¹‖) *
          ‖(Upstream.finiteQPoch (q * Q ^ (N - m)) Q m)⁻¹‖ := by ring
    _ ≤ (C₁ * C₂) * C₃ :=
      mul_le_mul
        (mul_le_mul (hC₁ (N - m) m) (hC₂ N m)
          (norm_nonneg _) hC₁0)
        (hC₃ (N - m) m) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0)

/-- The positive right correction is uniformly bounded on `n ≤ N` by four
shifted-prefix bounds.  The two non-Euler reciprocal families are exactly
the Bailey products `(AQ;Q)_∞` and `(Q/A;Q)_∞`; no stronger parameter
restriction is introduced. -/
theorem exists_cauchyRightPositiveCorrection_norm_bound
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hbailey : BaileyProductAdmissible a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, n ≤ N →
      ‖cauchyRightPositiveCorrection a q N n‖ ≤ C := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  rcases hbailey with
    ⟨_hqa, _hQa, _hnegaq, hAQ, hQA, _hqprod, _h1pa, _hnega, _hnegQa⟩
  have hQinf : qPochhammerInfinity Q Q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero Q hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_shiftedFinitePoch_norm_bound (Q / A) Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_norm_bound Q Q hQ
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound Q Q hQ hQinf
  obtain ⟨C₄, hC₄0, hC₄⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound (A * Q) Q hQ hAQ
  refine ⟨C₁ * C₂ * C₃ * C₄,
    mul_nonneg (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0) hC₄0, ?_⟩
  intro N n hn
  have hfiniteQ : Chapter01.QGauss.DenominatorAdmissible Q Q :=
    fun k => finiteQPoch_ne_zero_of_infinity_ne_zero Q Q hQ hQinf k
  have hdenQ := Chapter01.QGauss.denominatorAdmissible_shift_pow
    Q Q hfiniteQ N n
  rw [cauchyRightPositiveCorrection_eq_shifted
    a q N n hn hq (by simpa [Q] using hdenQ)]
  rw [div_eq_mul_inv, mul_inv_rev]
  simp only [norm_mul]
  calc
    (‖Upstream.finiteQPoch ((Q / A) * Q ^ (N - n)) Q n‖ *
          ‖Upstream.finiteQPoch (Q * Q ^ (N - n)) Q n‖) *
        (‖(Upstream.finiteQPoch ((A * Q) * Q ^ N) Q n)⁻¹‖ *
          ‖(Upstream.finiteQPoch (Q * Q ^ N) Q n)⁻¹‖) =
      ((‖Upstream.finiteQPoch ((Q / A) * Q ^ (N - n)) Q n‖ *
          ‖Upstream.finiteQPoch (Q * Q ^ (N - n)) Q n‖) *
        ‖(Upstream.finiteQPoch (Q * Q ^ N) Q n)⁻¹‖) *
          ‖(Upstream.finiteQPoch ((A * Q) * Q ^ N) Q n)⁻¹‖ := by ring
    _ ≤ ((C₁ * C₂) * C₃) * C₄ :=
      mul_le_mul
        (mul_le_mul
          (mul_le_mul (hC₁ (N - n) n) (hC₂ (N - n) n)
            (norm_nonneg _) hC₁0)
          (hC₃ N n) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0))
        (hC₄ N n) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0)

/-- The negative right correction has the companion uniform bound, with
`AQ` in the numerator and `Q/A` in the denominator.  These are the same
two product families already recorded by `BaileyProductAdmissible`. -/
theorem exists_cauchyRightNegativeCorrection_norm_bound
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hbailey : BaileyProductAdmissible a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, m ≤ N →
      ‖cauchyRightNegativeCorrection a q N m‖ ≤ C := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  rcases hbailey with
    ⟨_hqa, _hQa, _hnegaq, _hAQ, hQA, _hqprod, _h1pa, _hnega, _hnegQa⟩
  have hQinf : qPochhammerInfinity Q Q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero Q hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_shiftedFinitePoch_norm_bound Q Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_norm_bound (A * Q) Q hQ
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound Q Q hQ hQinf
  obtain ⟨C₄, hC₄0, hC₄⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound (Q / A) Q hQ hQA
  refine ⟨C₁ * C₂ * C₃ * C₄,
    mul_nonneg (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0) hC₄0, ?_⟩
  intro N m hm
  have hfiniteQ : Chapter01.QGauss.DenominatorAdmissible Q Q :=
    fun k => finiteQPoch_ne_zero_of_infinity_ne_zero Q Q hQ hQinf k
  have hdenQ := Chapter01.QGauss.denominatorAdmissible_shift_pow
    Q Q hfiniteQ N m
  rw [cauchyRightNegativeCorrection_eq_shifted
    a q N m hm hq (by simpa [Q] using hdenQ)]
  rw [div_eq_mul_inv, mul_inv_rev]
  simp only [norm_mul]
  calc
    (‖Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m‖ *
          ‖Upstream.finiteQPoch ((A * Q) * Q ^ (N - m)) Q m‖) *
        (‖(Upstream.finiteQPoch ((Q / A) * Q ^ N) Q m)⁻¹‖ *
          ‖(Upstream.finiteQPoch (Q * Q ^ N) Q m)⁻¹‖) =
      ((‖Upstream.finiteQPoch (Q * Q ^ (N - m)) Q m‖ *
          ‖Upstream.finiteQPoch ((A * Q) * Q ^ (N - m)) Q m‖) *
        ‖(Upstream.finiteQPoch (Q * Q ^ N) Q m)⁻¹‖) *
          ‖(Upstream.finiteQPoch ((Q / A) * Q ^ N) Q m)⁻¹‖ := by ring
    _ ≤ ((C₁ * C₂) * C₃) * C₄ :=
      mul_le_mul
        (mul_le_mul
          (mul_le_mul (hC₁ (N - m) m) (hC₂ (N - m) m)
            (norm_nonneg _) hC₁0)
          (hC₃ N m) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0))
        (hC₄ N m) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0)

end RNotes.PartII.Chapter03.Entry_3_4_1


