-- Prove2me | Definitions.hex_a5.hex_bc.Def_RNotes_PartII_Chapter03_Entry_3_4_1_NegativeEight
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_NegativeEight
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:46:28.263511+00:00
-- url     : https://prove2.me/theorems/a5bc75db-5985-526f-a17e-641f439b9da5
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_NegativeEight
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_NegativeEight` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_NegativeEight of the rnote repository at 10f18208.

import Definitions.hex_c7.hex_2b.Def_RNotes_PartII_Chapter03_Entry_3_4_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: strict-negative square-root-free bridge

This module isolates the strict-negative half of the centered finite Watson
specialization.  Its stable base module supplies the normalized conventional
coefficient and the finite reversal/deformation identities; this file proves
the six-by-six backward split and the cancellation-free reflected bridge.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open Chapter02.LimitingSearsThomae

/-! ## Strict-negative centered `8phi7` bridge

Moving from the central index `N` to `N-m` removes six numerator and six
denominator q-Pochhammer tails.  The very-well-poised linear factor changes
at the same time, so the backward numerator split is kept in a cleared form:
the central factor `1-a^2` belongs to the removed tail, while
`1-a^2 Q^(-2m)` remains beside the central coefficient.  This section first
records that exact finite split; the following reflection step identifies the
removed quotient with the negative homogeneous deformation and its two finite
Cauchy corrections.
-/

/-- The six numerator tails removed from the square-root-free `8phi7`
coefficient when the centered index moves from `0` to `-m`.  The factor
`1-a^2` is the central very-well-poised numerator, and the final power is the
loss from the conventional hypergeometric argument. -/
noncomputable def entryCauchyEightNegativeTailNum
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  (1 - a ^ 2) *
    Upstream.finiteQPoch (a ^ 2 * Q⁻¹ ^ (N + m)) Q m *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch (a * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((1 / t) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch (Q⁻¹ ^ (N + m)) Q m *
    (-a * t * Q ^ (2 * N + 1)) ^ m

/-- The six denominator tails removed by the same backward centered shift.
They are retained as finite products because the later reflection identity is
valid even when one of them vanishes. -/
noncomputable def entryCauchyEightNegativeTailDen
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ (N - m + 1)) Q m *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((a ^ 2 * Q * t) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch (a ^ 2 * Q ^ (N - m + 1)) Q m

/-- Backward split of the raw `8phi7` numerator at the central index.  The
identity is cross-multiplied by the negative-end very-well-poised factor, so
it remains valid at both singular loci and cancels no finite product. -/
theorem entryCauchyEightRawNum_neg_split
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0) :
    entryCauchyEightRawNum a q t N N *
        (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) =
      entryCauchyEightRawNum a q t N (N - m) *
        entryCauchyEightNegativeTailNum a q t N m := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q⁻¹ ^ (2 * N)
  let Z : ℂ := -a * t * Q ^ (2 * N + 1)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hN : N - m + m = N := Nat.sub_add_cancel hm
  have hcancel : Q⁻¹ ^ (N - m) * Q ^ (N - m) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - m) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - m) = Q⁻¹ ^ m := by
    have hpowN : Q ^ N = Q ^ m * Q ^ (N - m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpowN]
    field_simp [hQ]
  have hbase₂ : Q⁻¹ ^ (2 * N) * Q ^ (N - m) =
      Q⁻¹ ^ (N + m) := by
    rw [show 2 * N = (N + m) + (N - m) by omega, pow_add,
      mul_assoc, hcancel, mul_one]
  have hshift₀ : S * Q ^ (N - m) =
      a ^ 2 * Q⁻¹ ^ (N + m) := by
    dsimp [S]
    rw [mul_assoc, hbase₂]
  have hshift₁ : ((a * q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (a * q) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₂ : (a * Q⁻¹ ^ N) * Q ^ (N - m) =
      a * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₃ : ((1 / t) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (1 / t) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₄ : ((-a * q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (-a * q) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hvwpN : S * Q ^ (2 * N) = a ^ 2 := by
    have hc : Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ)]
    dsimp [S]
    rw [mul_assoc, hc, mul_one]
  have hvwpK : S * Q ^ (2 * (N - m)) =
      a ^ 2 * Q⁻¹ ^ (2 * m) := by
    have hc : Q⁻¹ ^ (2 * (N - m)) * Q ^ (2 * (N - m)) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * (N - m)) hQ)]
    dsimp [S]
    rw [show 2 * N = 2 * m + 2 * (N - m) by omega, pow_add]
    calc
      a ^ 2 * (Q⁻¹ ^ (2 * m) * Q⁻¹ ^ (2 * (N - m))) *
            Q ^ (2 * (N - m)) =
          a ^ 2 * Q⁻¹ ^ (2 * m) *
            (Q⁻¹ ^ (2 * (N - m)) * Q ^ (2 * (N - m))) := by ring
      _ = a ^ 2 * Q⁻¹ ^ (2 * m) := by rw [hc]; ring
  have hp₀ := finiteQPoch_add S Q (N - m) m
  have hp₁ := finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₂ := finiteQPoch_add (a * Q⁻¹ ^ N) Q (N - m) m
  have hp₃ := finiteQPoch_add ((1 / t) * Q⁻¹ ^ N) Q (N - m) m
  have hp₄ := finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₅ := finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q (N - m) m
  rw [hN] at hp₀ hp₁ hp₂ hp₃ hp₄ hp₅
  have hZ : Z ^ N = Z ^ (N - m) * Z ^ m := by
    rw [← pow_add, hN]
  unfold entryCauchyEightRawNum entryCauchyEightNegativeTailNum
  dsimp only
  rw [hp₀, hp₁, hp₂, hp₃, hp₄, hp₅,
    hshift₀, hshift₁, hshift₂, hshift₃, hshift₄, hbase₂,
    hvwpN, hvwpK]
  dsimp [S, Z, Q] at hZ ⊢
  rw [hZ]
  ring

/-- Backward split of the raw `8phi7` denominator.  Since its
very-well-poised prefactor is independent of the summation index, ordinary
finite-product addition gives an exact split without an auxiliary factor. -/
theorem entryCauchyEightRawDen_neg_split
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0) :
    entryCauchyEightRawDen a q t N N =
      entryCauchyEightRawDen a q t N (N - m) *
        entryCauchyEightNegativeTailDen a q t N m := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hN : N - m + m = N := Nat.sub_add_cancel hm
  have hcancel : Q⁻¹ ^ (N - m) * Q ^ (N - m) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - m) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - m) = Q⁻¹ ^ m := by
    have hpowN : Q ^ N = Q ^ m * Q ^ (N - m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpowN]
    field_simp [hQ]
  have hshift₀ : Q * Q ^ (N - m) = Q ^ (N - m + 1) := by
    rw [pow_succ']
  have hshift₁ : ((a * q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (a * q) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₂ : ((a * Q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (a * Q) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₃ : ((a ^ 2 * Q * t) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (a ^ 2 * Q * t) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₄ : ((-a * q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (-a * q) * Q⁻¹ ^ m := by rw [mul_assoc, hbase]
  have hshift₅ : (a ^ 2 * Q) * Q ^ (N - m) =
      a ^ 2 * Q ^ (N - m + 1) := by rw [pow_succ']; ring
  have hp₀ := finiteQPoch_add Q Q (N - m) m
  have hp₁ := finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₂ := finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₃ := finiteQPoch_add
    ((a ^ 2 * Q * t) * Q⁻¹ ^ N) Q (N - m) m
  have hp₄ := finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₅ := finiteQPoch_add (a ^ 2 * Q) Q (N - m) m
  rw [hN] at hp₀ hp₁ hp₂ hp₃ hp₄ hp₅
  unfold entryCauchyEightRawDen entryCauchyEightNegativeTailDen
  dsimp only
  rw [hp₀, hp₁, hp₂, hp₃, hp₄, hp₅,
    hshift₀, hshift₁, hshift₂, hshift₃, hshift₄, hshift₅]
  dsimp [Q]
  ring

/-- Numerator of the negative right deformation multiplied by its two finite
Cauchy corrections.  Writing the product homogeneously isolates all possible
zero factors and makes the subsequent reflection identity cancellation-free. -/
noncomputable def cauchyRightNegativeNum
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  (Upstream.finiteQPoch (-Q / a) Q m * (-(a⁻¹ ^ 3)) ^ m *
      inverseParameterDeformation Q (A * t) m * Q ^ (m ^ 2)) *
    (inverseParameterDeformation Q (Q ^ N) m *
      inverseParameterDeformation Q (A * Q ^ N) m)

/-- Denominator of the same negative deformation-correction product.  The
triangular base power clears the two reciprocal finite Cauchy parameters. -/
noncomputable def cauchyRightNegativeDen
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  (Upstream.finiteQPoch (-1 / a) Q m *
      Upstream.finiteQPoch (Q * t) Q m) *
    (Q ^ (2 * Nat.choose m 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      Upstream.finiteQPoch (Q ^ (N + 1) / A) Q m)

/-- Reflected very-well-poised telescope for a negative centered index.
The extra monomial `Q^(-2m)` is forced by reversing the two factors at
`1/a` and `-1/a`; it is later absorbed by the quadratic deformation weight. -/
theorem cauchyRightNegative_vwp_cleared
    (a q : ℂ) (m : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) *
        Upstream.finiteQPoch (1 / a) (q ^ 2) m *
        Upstream.finiteQPoch (-1 / a) (q ^ 2) m =
      (1 - a ^ 2) * (q ^ 2)⁻¹ ^ (2 * m) *
        Upstream.finiteQPoch ((q ^ 2) / a) (q ^ 2) m *
        Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hpos := finiteQPoch_parameter_shift (1 / a) Q m
  have hneg := finiteQPoch_parameter_shift (-1 / a) Q m
  have hpos' :
      (a - 1) * Upstream.finiteQPoch (Q / a) Q m =
        (a - Q ^ m) * Upstream.finiteQPoch (1 / a) Q m := by
    have h := congrArg (fun z : ℂ => a * z) hpos
    rw [show (1 / a) * Q = Q / a by ring] at h
    convert h using 1 <;> (try rfl) <;> field_simp [ha]
  have hneg' :
      (a + 1) * Upstream.finiteQPoch (-Q / a) Q m =
        (a + Q ^ m) * Upstream.finiteQPoch (-1 / a) Q m := by
    have h := congrArg (fun z : ℂ => a * z) hneg
    rw [show (-1 / a) * Q = -Q / a by ring] at h
    convert h using 1 <;> (try rfl) <;> field_simp [ha] <;> ring
  have hproduct :
      (a ^ 2 - Q ^ (2 * m)) *
          Upstream.finiteQPoch (1 / a) Q m *
          Upstream.finiteQPoch (-1 / a) Q m =
        (a ^ 2 - 1) * Upstream.finiteQPoch (Q / a) Q m *
          Upstream.finiteQPoch (-Q / a) Q m := by
    rw [show a ^ 2 - Q ^ (2 * m) =
        (a - Q ^ m) * (a + Q ^ m) by
      rw [show Q ^ (2 * m) = (Q ^ m) ^ 2 by
        rw [Nat.mul_comm 2 m, pow_mul]]
      ring,
      show a ^ 2 - 1 = (a - 1) * (a + 1) by ring]
    calc
      ((a - Q ^ m) * (a + Q ^ m)) *
            Upstream.finiteQPoch (1 / a) Q m *
            Upstream.finiteQPoch (-1 / a) Q m =
          ((a - Q ^ m) * Upstream.finiteQPoch (1 / a) Q m) *
            ((a + Q ^ m) * Upstream.finiteQPoch (-1 / a) Q m) := by ring
      _ = ((a - 1) * Upstream.finiteQPoch (Q / a) Q m) *
            ((a + 1) * Upstream.finiteQPoch (-Q / a) Q m) := by
        rw [← hpos', ← hneg']
      _ = _ := by ring
  have hpow : Q⁻¹ ^ (2 * m) * Q ^ (2 * m) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * m) hQ)]
  calc
    (1 - a ^ 2 * Q⁻¹ ^ (2 * m)) *
          Upstream.finiteQPoch (1 / a) Q m *
          Upstream.finiteQPoch (-1 / a) Q m =
        -Q⁻¹ ^ (2 * m) *
          ((a ^ 2 - Q ^ (2 * m)) *
            Upstream.finiteQPoch (1 / a) Q m *
            Upstream.finiteQPoch (-1 / a) Q m) := by
      rw [show 1 = Q⁻¹ ^ (2 * m) * Q ^ (2 * m) by rw [hpow]]
      ring
    _ = -Q⁻¹ ^ (2 * m) *
        ((a ^ 2 - 1) * Upstream.finiteQPoch (Q / a) Q m *
          Upstream.finiteQPoch (-Q / a) Q m) := by rw [hproduct]
    _ = _ := by
      dsimp [Q]
      ring

/-- Reversing all twelve removed `8phi7` tails identifies their quotient
with the negative right deformation and both finite Cauchy corrections.  The
very-well-poised factor is kept on the negative endpoint, and every equality
is cross-multiplied; hence no q-Pochhammer factor is assumed nonzero. -/
theorem cauchyRightNegative_tail_cleared
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) *
        entryCauchyEightNegativeTailDen a q t N m *
        cauchyRightNegativeDen a q t N m =
      cauchyRightNegativeNum a q t N m *
        entryCauchyEightNegativeTailNum a q t N m := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  let Z : ℂ := -a * t * Q ^ (2 * N + 1)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hAt : A * t ≠ 0 := mul_ne_zero hA ht
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have hAQN : A * Q ^ N ≠ 0 := mul_ne_zero hA hQN
  have hDAt := finitePoch_inv_mul_pow_eq_deformation Q (A * t) hAt m
  have hDQN := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) hQN m
  have hDAQN := finitePoch_inv_mul_pow_eq_deformation Q
    (A * Q ^ N) hAQN m
  have hInvQN : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  rw [hInvQN] at hDQN
  have hInvAQN : 1 / (A * Q ^ N) = Q⁻¹ ^ N / A := by
    rw [inv_pow]
    field_simp [hA, hQ]
  rw [hInvAQN] at hDAQN
  have hpowSub : Q ^ (N - m) = Q ^ N * Q⁻¹ ^ m := by
    rw [inv_pow]
    field_simp [hQ]
    rw [← pow_add]
    congr 1
    omega
  have hn₀ : A * Q⁻¹ ^ (N + m) =
      (A * Q⁻¹ ^ N) * Q⁻¹ ^ m := by rw [pow_add]; ring
  have hn₅ : Q⁻¹ ^ (N + m) = Q⁻¹ ^ N * Q⁻¹ ^ m := by rw [pow_add]
  have hd₀ : Q ^ (N - m + 1) = Q ^ (N + 1) * Q⁻¹ ^ m := by
    rw [show N - m + 1 = (N - m) + 1 by omega, pow_add, hpowSub]
    rw [pow_one, pow_succ]
    ring
  have hd₅ : A * Q ^ (N - m + 1) =
      (A * Q ^ (N + 1)) * Q⁻¹ ^ m := by rw [hd₀]; ring
  have hxn₀ : A * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hA (pow_ne_zero N (inv_ne_zero hQ))
  have hxn₁ : a * q ≠ 0 := mul_ne_zero ha hq
  have hxn₂ : a ≠ 0 := ha
  have hxn₃ : 1 / t ≠ 0 := one_div_ne_zero ht
  have hxn₄ : -a * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hq
  have hxn₅ : Q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hQ)
  have hyd₀ : Q ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hQ
  have hyd₁ : a * q ≠ 0 := hxn₁
  have hyd₂ : a * Q ≠ 0 := mul_ne_zero ha hQ
  have hyd₃ : A * Q * t ≠ 0 := mul_ne_zero (mul_ne_zero hA hQ) ht
  have hyd₄ : -a * q ≠ 0 := hxn₄
  have hyd₅ : A * Q ^ (N + 1) ≠ 0 := mul_ne_zero hA hyd₀
  have hrn₀ : Q / (A * Q⁻¹ ^ N) = Q ^ (N + 1) / A := by
    rw [inv_pow]
    field_simp [hA, hQ]
    rw [pow_succ']
  have hrn₁ : Q / (a * q) = q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hrn₂ : Q / a = Q / a := rfl
  have hrn₃ : Q / (1 / t) = Q * t := by field_simp [ht]
  have hrn₄ : Q / (-a * q) = -q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hrn₅ : Q / Q⁻¹ ^ N = Q ^ (N + 1) := by
    rw [inv_pow]
    field_simp [hQ]
    rw [pow_succ']
  have hrd₀ : Q / Q ^ (N + 1) = Q⁻¹ ^ N := by
    rw [inv_pow]
    field_simp [hQ]
    rw [pow_succ']
  have hrd₁ : Q / (a * q) = q / a := hrn₁
  have hrd₂ : Q / (a * Q) = 1 / a := by field_simp [ha, hQ]
  have hrd₃ : Q / (A * Q * t) = 1 / (A * t) := by
    field_simp [hA, hQ, ht]
  have hrd₄ : Q / (-a * q) = -q / a := hrn₄
  have hrd₅ : Q / (A * Q ^ (N + 1)) = Q⁻¹ ^ N / A := by
    rw [inv_pow]
    field_simp [hA, hQ]
    rw [pow_succ']
  have hvwp := cauchyRightNegative_vwp_cleared a q m ha hq
  change
    (1 - A * Q⁻¹ ^ (2 * m)) *
        Upstream.finiteQPoch (1 / a) Q m *
        Upstream.finiteQPoch (-1 / a) Q m =
      (1 - A) * Q⁻¹ ^ (2 * m) *
        Upstream.finiteQPoch (Q / a) Q m *
        Upstream.finiteQPoch (-Q / a) Q m at hvwp
  let Bd : ℂ :=
    (-Q ^ (N + 1)) * (-(a * q)) * (-(a * Q)) *
      (-(A * Q * t)) * (-(-a * q)) * (-(A * Q ^ (N + 1)))
  let Bn : ℂ :=
    (-(A * Q⁻¹ ^ N)) * (-(a * q)) * (-a) * (-(1 / t)) *
      (-(-a * q)) * (-Q⁻¹ ^ N) * Z
  let Br : ℂ :=
    (-(a⁻¹ ^ 3)) * (A * t) * Q ^ N * (A * Q ^ N) * Bn
  have hbase : Q⁻¹ ^ 2 * Bd = Br * Q := by
    have hc : (Q ^ N) ^ 2 * ((1 / Q) ^ N) ^ 2 = 1 := by
      rw [one_div, inv_pow, ← mul_pow,
        mul_inv_cancel₀ (pow_ne_zero N hQ), one_pow]
    have hp₁ : (Q ^ (N + 1)) ^ 2 = Q ^ (2 * N + 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hp₂ : Q * Q ^ (2 * N + 1) = Q ^ (2 * N + 2) := by
      rw [← pow_succ']
    dsimp [Bd, Br, Bn, Z, A]
    rw [inv_pow]
    field_simp [ha, hQ, ht]
    calc
      -(Q ^ (N + 1)) ^ 2 = -Q ^ (2 * N + 2) := by rw [hp₁]
      _ = -(Q * Q ^ (2 * N + 1)) := by rw [hp₂]
      _ = -(Q * ((Q ^ N) ^ 2 * ((1 / Q) ^ N) ^ 2) *
          Q ^ (2 * N + 1)) := by rw [hc]; ring
      _ = -(Q * (Q ^ N) ^ 2 * ((1 / Q) ^ N) ^ 2 *
          Q ^ (2 * N + 1)) := by ring
  have htri : m + 2 * Nat.choose m 2 = m ^ 2 := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hchoose : 2 * Nat.choose m 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one m)
      have hpred : 1 + (m - 1) = m := by omega
      rw [hchoose, show m + m * (m - 1) = m * (1 + (m - 1)) by ring,
        hpred, pow_two]
  let Lscalar : ℂ := Bd ^ m * Q ^ (2 * Nat.choose m 2)
  let Rscalar : ℂ := Br ^ m * Q ^ (m ^ 2)
  have hinv : Q⁻¹ ^ (2 * m) = (Q⁻¹ ^ 2) ^ m := by rw [pow_mul]
  have hscalar : Q⁻¹ ^ (2 * m) * Lscalar = Rscalar := by
    calc
      Q⁻¹ ^ (2 * m) * Lscalar =
          (Q⁻¹ ^ 2 * Bd) ^ m * Q ^ (2 * Nat.choose m 2) := by
        dsimp [Lscalar]
        rw [hinv]
        calc
          (Q⁻¹ ^ 2) ^ m * (Bd ^ m * Q ^ (2 * Nat.choose m 2)) =
              ((Q⁻¹ ^ 2) ^ m * Bd ^ m) *
                Q ^ (2 * Nat.choose m 2) := by ring
          _ = _ := by rw [← mul_pow]
      _ = (Br * Q) ^ m * Q ^ (2 * Nat.choose m 2) := by rw [hbase]
      _ = Br ^ m * Q ^ (m + 2 * Nat.choose m 2) := by
        rw [mul_pow, pow_add]
        ring
      _ = Rscalar := by rw [htri]
  unfold entryCauchyEightNegativeTailNum entryCauchyEightNegativeTailDen
    cauchyRightNegativeNum cauchyRightNegativeDen
  dsimp only
  rw [← hDAt, ← hDQN, ← hDAQN, hn₀, hn₅, hd₅, hd₀]
  rw [finiteQPoch_reverse (A * Q⁻¹ ^ N) Q hxn₀ hQ m,
    finiteQPoch_reverse (a * q) Q hxn₁ hQ m,
    finiteQPoch_reverse a Q hxn₂ hQ m,
    finiteQPoch_reverse (1 / t) Q hxn₃ hQ m,
    finiteQPoch_reverse (-a * q) Q hxn₄ hQ m,
    finiteQPoch_reverse (Q⁻¹ ^ N) Q hxn₅ hQ m,
    finiteQPoch_reverse (Q ^ (N + 1)) Q hyd₀ hQ m,
    finiteQPoch_reverse (a * Q) Q hyd₂ hQ m,
    finiteQPoch_reverse (A * Q * t) Q hyd₃ hQ m,
    finiteQPoch_reverse (A * Q ^ (N + 1)) Q hyd₅ hQ m]
  rw [hrn₀, hrn₁, hrn₂, hrn₃, hrn₄, hrn₅,
    hrd₀, hrd₂, hrd₃, hrd₅]
  let T : ℂ := Q⁻¹ ^ (m * (m + 1) / 2)
  let C : ℂ :=
    Upstream.finiteQPoch (q / a) Q m *
      Upstream.finiteQPoch (-q / a) Q m *
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q m *
      Upstream.finiteQPoch (1 / (A * t)) Q m *
      Upstream.finiteQPoch (Q⁻¹ ^ N / A) Q m *
      Upstream.finiteQPoch (Q * t) Q m *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      Upstream.finiteQPoch (Q ^ (N + 1) / A) Q m * T ^ 6
  calc
    _ = C *
        ((1 - A * Q⁻¹ ^ (2 * m)) *
          Upstream.finiteQPoch (1 / a) Q m *
          Upstream.finiteQPoch (-1 / a) Q m) * Lscalar := by
      dsimp [C, T, Lscalar, Bd, A, Q]
      simp only [mul_pow]
      ring
    _ = C *
        ((1 - A) * Q⁻¹ ^ (2 * m) *
          Upstream.finiteQPoch (Q / a) Q m *
          Upstream.finiteQPoch (-Q / a) Q m) * Lscalar := by
      rw [hvwp]
    _ = C * ((1 - A) * Upstream.finiteQPoch (Q / a) Q m *
          Upstream.finiteQPoch (-Q / a) Q m) *
        (Q⁻¹ ^ (2 * m) * Lscalar) := by ring
    _ = C * ((1 - A) * Upstream.finiteQPoch (Q / a) Q m *
          Upstream.finiteQPoch (-Q / a) Q m) * Rscalar := by
      rw [hscalar]
    _ = _ := by
      dsimp [C, T, Rscalar, Br, Bn, Z, A, Q]
      simp only [mul_pow]
      ring

/-- Complete denominator-free bridge for the strict-negative centered
`8phi7` coefficient.  The endpoint factor `1-a^2 Q^(-2m)` is retained on
both sides: the backward raw split and the reflected deformation are valid
at its zeros, but cancelling it would silently discard those coefficients. -/
theorem entryCauchyEight_negative_cleared
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyEightRawNum a q t N (N - m) *
        entryCauchyEightRawDen a q t N N *
        (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) *
        cauchyRightNegativeDen a q t N m =
      entryCauchyEightRawNum a q t N N *
        cauchyRightNegativeNum a q t N m *
        entryCauchyEightRawDen a q t N (N - m) *
        (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) := by
  have hnum := entryCauchyEightRawNum_neg_split a q t N m hm hq
  have hden := entryCauchyEightRawDen_neg_split a q t N m hm hq
  have hlocal := cauchyRightNegative_tail_cleared
    a q t N m hm ha hq ht
  rw [hden]
  calc
    _ = entryCauchyEightRawNum a q t N (N - m) *
          entryCauchyEightRawDen a q t N (N - m) *
          ((1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) *
            entryCauchyEightNegativeTailDen a q t N m *
            cauchyRightNegativeDen a q t N m) := by ring
    _ = entryCauchyEightRawNum a q t N (N - m) *
          entryCauchyEightRawDen a q t N (N - m) *
          (cauchyRightNegativeNum a q t N m *
            entryCauchyEightNegativeTailNum a q t N m) := by
      rw [hlocal]
    _ = entryCauchyEightRawDen a q t N (N - m) *
          cauchyRightNegativeNum a q t N m *
          (entryCauchyEightRawNum a q t N (N - m) *
            entryCauchyEightNegativeTailNum a q t N m) := by ring
    _ = entryCauchyEightRawDen a q t N (N - m) *
          cauchyRightNegativeNum a q t N m *
          (entryCauchyEightRawNum a q t N N *
            (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m))) := by rw [← hnum]
    _ = _ := by ring

/-- Source-index form of the strict-negative right bridge.  The natural
terminating coordinate for `Int.negSucc r` is `N-1-r`, and its reflection
length is exactly `r+1`. -/
theorem entryCauchyEight_negSucc_cleared
    (a q t : ℂ) (N r : ℕ) (hr : r < N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyEightRawNum a q t N (N - 1 - r) *
        entryCauchyEightRawDen a q t N N *
        (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * (r + 1))) *
        cauchyRightNegativeDen a q t N (r + 1) =
      entryCauchyEightRawNum a q t N N *
        cauchyRightNegativeNum a q t N (r + 1) *
        entryCauchyEightRawDen a q t N (N - 1 - r) *
        (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * (r + 1))) := by
  have hm : r + 1 ≤ N := by omega
  have hk : N - (r + 1) = N - 1 - r := by omega
  simpa only [hk] using
    entryCauchyEight_negative_cleared a q t N (r + 1) hm ha hq ht


end RNotes.PartII.Chapter03.Entry_3_4_1


