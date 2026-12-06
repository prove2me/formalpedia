-- Prove2me | Definitions.hex_8e.hex_99.Def_RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousWatson
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousWatson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:47:31.387604+00:00
-- url     : https://prove2.me/theorems/8e997ac4-05fb-554e-a22a-6bd3950a2a05
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_HomogeneousWatson
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_HomogeneousWatson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_HomogeneousWatson of the rnote repository at 10f18208.

import Definitions.hex_02.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_FiniteWatson
import Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: homogeneous finite Watson coefficients

The finite specialization for Entry 3.4.2 still contains the reciprocal
parameter `d=1/t`, where the source coordinate is
`t=-tau*(q^2)^N`.  Substitution of `t=0` into the conventional Watson
coefficients would therefore lose the limit: Lean's totalized inverse turns
`1/0` into zero, whereas the product `(1/t;Q)_k` grows like `t^-k`.

This file removes that artificial singularity before taking an endpoint.
For a general numerator `C/t`, the elementary identity

```text
  (C/t;Q)_k t^k = product_{r<k} (t-C Q^r)
```

replaces the reciprocal q-Pochhammer by a polynomial.  The `8phi7`
coefficient uses the case `C=1`; the `4phi3` coefficient contains two such
products, whose common `t^k` scale cancels.  All statements below are finite
algebra.  No convergence theorem and no value at an infinite parameter is
used.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open RNotes.Foundation.FiniteWatson
open Chapter02.LimitingSearsThomae
open Filter Topology

/-! ## A scaled reciprocal-parameter polynomial -/

/-- The homogeneous polynomial associated with the finite product
`(C/t;Q)_k`.  The explicit product presentation is meaningful even when
`t=0` or `C=0`. -/
noncomputable def scaledInverseParameterDeformation
    (Q C t : ℂ) (k : ℕ) : ℂ :=
  ∏ r ∈ Finset.range k, (t - C * Q ^ r)

@[simp] theorem scaledInverseParameterDeformation_zero
    (Q C t : ℂ) :
    scaledInverseParameterDeformation Q C t 0 = 1 := by
  simp [scaledInverseParameterDeformation]

/-- Appending one factor exposes the finite polynomial recurrence. -/
theorem scaledInverseParameterDeformation_succ
    (Q C t : ℂ) (k : ℕ) :
    scaledInverseParameterDeformation Q C t (k + 1) =
      scaledInverseParameterDeformation Q C t k * (t - C * Q ^ k) := by
  simp [scaledInverseParameterDeformation, Finset.prod_range_succ]

/-- Away from the homogeneous endpoint, multiplying `(C/t;Q)_k` by
`t^k` gives its polynomial model exactly. -/
theorem finitePoch_div_mul_pow_eq_scaledDeformation
    (Q C t : ℂ) (ht : t ≠ 0) (k : ℕ) :
    Upstream.finiteQPoch (C / t) Q k * t ^ k =
      scaledInverseParameterDeformation Q C t k := by
  induction k with
  | zero => simp [scaledInverseParameterDeformation]
  | succ k ih =>
      rw [Upstream.finiteQPoch_succ, pow_succ,
        scaledInverseParameterDeformation_succ, ← ih]
      field_simp [ht]

/-- The unscaled deformation used elsewhere in Part II is the special case
`C=1`.  Recording the equality prevents two polynomial models of the same
reciprocal parameter from drifting apart. -/
theorem scaledInverseParameterDeformation_one
    (Q t : ℂ) (k : ℕ) :
    scaledInverseParameterDeformation Q 1 t k =
      inverseParameterDeformation Q t k := by
  unfold scaledInverseParameterDeformation inverseParameterDeformation
  apply Finset.prod_congr rfl
  intro r hr
  ring

/-- At `t=0` the scaled product has the expected signed triangular value.
This is the exact finite endpoint used in both Watson coefficients. -/
theorem scaledInverseParameterDeformation_at_zero
    (Q C : ℂ) (k : ℕ) :
    scaledInverseParameterDeformation Q C 0 k =
      (-C) ^ k * Q ^ Nat.choose k 2 := by
  induction k with
  | zero => simp [scaledInverseParameterDeformation]
  | succ k ih =>
      rw [scaledInverseParameterDeformation_succ, ih, RNotes.choose_two_succ,
        pow_add, pow_succ]
      ring

/-! ## Generic homogeneous Watson coefficients -/

/-- Watson's terminating `8phi7` coefficient with `d=1/t`, after combining
the singular numerator `(1/t;Q)_k` with the factor `t^k` in the series
argument.  The moving lower parameter becomes the polynomial coordinate
`a*Q*t`. -/
noncomputable def watsonHomogeneousEightPhiTerm
    (a Q b c e t : ℂ) (L k : ℕ) : ℂ :=
  (1 - a * Q ^ (2 * k)) / (1 - a) *
    ((Upstream.finiteQPoch a Q k * Upstream.finiteQPoch b Q k *
        Upstream.finiteQPoch c Q k *
        scaledInverseParameterDeformation Q 1 t k *
        Upstream.finiteQPoch e Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ L) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (a * Q / b) Q k *
        Upstream.finiteQPoch (a * Q / c) Q k *
        Upstream.finiteQPoch (a * Q * t) Q k *
        Upstream.finiteQPoch (a * Q / e) Q k *
        Upstream.finiteQPoch (a * Q ^ (L + 1)) Q k)) *
    (a ^ 2 * Q ^ (L + 2) / (b * c * e)) ^ k

/-- Watson's terminating `4phi3` coefficient with `d=1/t`, after cancelling
the common homogeneous power from `(1/t;Q)_k` and
`((e*Q^-L/a)/t;Q)_k`.  The quotient of the two polynomial deformations is
well-defined at `t=0` whenever its explicit endpoint denominator is
nonzero. -/
noncomputable def watsonHomogeneousFourPhiTerm
    (a Q b c e t : ℂ) (L k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (Q⁻¹ ^ L) Q k *
      scaledInverseParameterDeformation Q 1 t k *
      Upstream.finiteQPoch e Q k *
      Upstream.finiteQPoch (a * Q / (b * c)) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (a * Q / b) Q k *
      Upstream.finiteQPoch (a * Q / c) Q k *
      scaledInverseParameterDeformation Q (e * Q⁻¹ ^ L / a) t k) *
    Q ^ k

/-- The standard Watson prefactor after the same substitution `d=1/t`.
Unlike the two summands, it needs no extra deformation product: both moving
parameters are already polynomial in `t`. -/
noncomputable def watsonHomogeneousPrefactor
    (a Q e t : ℂ) (L : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * Q) Q L *
      Upstream.finiteQPoch (a * Q * t / e) Q L /
    (Upstream.finiteQPoch (a * Q * t) Q L *
      Upstream.finiteQPoch (a * Q / e) Q L)

/-! ## Exact bridges away from the endpoint -/

/-- The conventional `8phi7` coefficient with reciprocal parameter `1/t`
is exactly its homogeneous polynomial presentation for nonzero `t`.  The
nonvanishing assumptions on `b,c,e` are used only to verify the displayed
series argument after extracting its single factor of `t`. -/
theorem watsonStandardEightPhiTerm_eq_homogeneous
    (a Q b c e t : ℂ) (L k : ℕ)
    (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) (ht : t ≠ 0) :
    watsonStandardEightPhiTerm a Q b c (1 / t) e L k =
      watsonHomogeneousEightPhiTerm a Q b c e t L k := by
  have hlower : a * Q / (1 / t) = a * Q * t := by
    field_simp [ht]
  have hargument :
      a ^ 2 * Q ^ (L + 2) / (b * c * (1 / t) * e) =
        (a ^ 2 * Q ^ (L + 2) / (b * c * e)) * t := by
    field_simp [hb, hc, he, ht]
  have hhom := finitePoch_div_mul_pow_eq_scaledDeformation
    Q 1 t ht k
  simp only [one_div] at hhom
  unfold watsonStandardEightPhiTerm watsonHomogeneousEightPhiTerm
  rw [hlower, hargument, mul_pow]
  simp only [one_mul, div_eq_mul_inv]
  rw [← hhom]
  ring

/-- The conventional `4phi3` coefficient has two reciprocal products.  On
the nonzero locus their common power `t^-k` cancels, leaving the quotient of
the two scaled deformation polynomials. -/
theorem watsonStandardFourPhiTerm_eq_homogeneous
    (a Q b c e t : ℂ) (L k : ℕ)
    (ha : a ≠ 0) (ht : t ≠ 0) :
    watsonStandardFourPhiTerm a Q b c (1 / t) e L k =
      watsonHomogeneousFourPhiTerm a Q b c e t L k := by
  let C : ℂ := e * Q⁻¹ ^ L / a
  have hparameter : (1 / t) * e * Q⁻¹ ^ L / a = C / t := by
    dsimp [C]
    field_simp [ht]
  have hnum := finitePoch_div_mul_pow_eq_scaledDeformation
    Q 1 t ht k
  have hden := finitePoch_div_mul_pow_eq_scaledDeformation
    Q C t ht k
  simp only [one_div] at hnum
  have htk : t ^ k ≠ 0 := pow_ne_zero k ht
  have hratio :
      Upstream.finiteQPoch t⁻¹ Q k /
          Upstream.finiteQPoch (C / t) Q k =
        scaledInverseParameterDeformation Q 1 t k /
          scaledInverseParameterDeformation Q C t k := by
    rw [← hnum, ← hden]
    field_simp [htk]
  unfold watsonStandardFourPhiTerm watsonHomogeneousFourPhiTerm
  rw [hparameter]
  dsimp only [C] at hratio ⊢
  simp only [one_mul, div_eq_mul_inv] at hratio ⊢
  calc
    _ = (Upstream.finiteQPoch (Q⁻¹ ^ L) Q k *
            Upstream.finiteQPoch e Q k *
            Upstream.finiteQPoch (a * Q * (b * c)⁻¹) Q k *
            (Upstream.finiteQPochhammer Q k *
              Upstream.finiteQPoch (a * Q * b⁻¹) Q k *
              Upstream.finiteQPoch (a * Q * c⁻¹) Q k)⁻¹) *
          (Upstream.finiteQPoch t⁻¹ Q k *
            (Upstream.finiteQPoch
              (e * Q⁻¹ ^ L * a⁻¹ * t⁻¹) Q k)⁻¹) * Q ^ k := by
        ring
    _ = (Upstream.finiteQPoch (Q⁻¹ ^ L) Q k *
            Upstream.finiteQPoch e Q k *
            Upstream.finiteQPoch (a * Q * (b * c)⁻¹) Q k *
            (Upstream.finiteQPochhammer Q k *
              Upstream.finiteQPoch (a * Q * b⁻¹) Q k *
              Upstream.finiteQPoch (a * Q * c⁻¹) Q k)⁻¹) *
          (scaledInverseParameterDeformation Q 1 t k *
            (scaledInverseParameterDeformation Q
              (e * Q⁻¹ ^ L * a⁻¹) t k)⁻¹) * Q ^ k := by
        rw [hratio]
    _ = _ := by ring

/-- The finite Watson prefactor is already polynomial after `d=1/t` is
cleared from its two moving parameters. -/
theorem watsonStandardPrefactor_eq_homogeneous
    (a Q e t : ℂ) (L : ℕ) (he : e ≠ 0) (ht : t ≠ 0) :
    watsonStandardPrefactor a Q (1 / t) e L =
      watsonHomogeneousPrefactor a Q e t L := by
  have hnum : a * Q / ((1 / t) * e) = a * Q * t / e := by
    field_simp [he, ht]
  have hden : a * Q / (1 / t) = a * Q * t := by
    field_simp [ht]
  unfold watsonStandardPrefactor watsonHomogeneousPrefactor
  rw [hnum, hden]

/-! ## Entry 3.4.2 in centered homogeneous coordinates -/

/-- The homogeneous coordinate corresponding to the centered reciprocal
Watson parameter.  With `Q=q^2`, the source parameter
`(-1/tau)Q^-N` is `1 / centeredHomogeneousParameter q tau N` whenever
`q` and `tau` are nonzero. -/
noncomputable def centeredHomogeneousParameter
    (q τ : ℂ) (N : ℕ) : ℂ :=
  -τ * (q ^ 2) ^ N

/-- The centered `8phi7` coefficient after polynomial homogenization of
the reciprocal auxiliary parameter. -/
noncomputable def centeredHomogeneousEightPhiTerm
    (a q τ : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2 * Q
  watsonHomogeneousEightPhiTerm
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-a * q) * Q⁻¹ ^ N)
    (centeredHomogeneousParameter q τ N)
    (2 * N) (Int.toNat ((N : ℤ) + j))

/-- The centered `4phi3` coefficient in the same homogeneous coordinate.
Its quotient of scaled deformation polynomials retains the cancellation
between the two reciprocal finite products at `tau=0`. -/
noncomputable def centeredHomogeneousFourPhiTerm
    (a q τ : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2 * Q
  watsonHomogeneousFourPhiTerm
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-a * q) * Q⁻¹ ^ N)
    (centeredHomogeneousParameter q τ N)
    (2 * N) (Int.toNat ((N : ℤ) + j))

/-- The centered finite Watson prefactor after homogenization. -/
noncomputable def centeredHomogeneousPrefactor
    (a q τ : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2 * Q
  watsonHomogeneousPrefactor
    (A * Q⁻¹ ^ (2 * N)) Q
    ((-a * q) * Q⁻¹ ^ N)
    (centeredHomogeneousParameter q τ N) (2 * N)

/-- The singular centered parameter is exactly reciprocal to the polynomial
coordinate away from `tau=0`. -/
theorem centeredReciprocalParameter_eq
    (q τ : ℂ) (N : ℕ) (hq : q ≠ 0) (hτ : τ ≠ 0) :
    (-1 / τ) * (q ^ 2)⁻¹ ^ N =
      1 / centeredHomogeneousParameter q τ N := by
  unfold centeredHomogeneousParameter
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hQN : (q ^ 2) ^ N ≠ 0 := pow_ne_zero N hQ
  rw [inv_pow]
  field_simp [hτ, hQN]

/-- Exact termwise identification of the conventional and homogeneous
centered `8phi7` coefficients on the punctured `tau`-plane. -/
theorem centeredWatsonEightPhiTerm_eq_homogeneous
    (a q τ : ℂ) (N : ℕ) (j : ℤ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hτ : τ ≠ 0) :
    centeredWatsonEightPhiTerm a q τ N j =
      centeredHomogeneousEightPhiTerm a q τ N j := by
  let Q := q ^ 2
  let A := a ^ 2 * Q
  let t := centeredHomogeneousParameter q τ N
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have ht : t ≠ 0 := by
    dsimp [t, centeredHomogeneousParameter, Q]
    exact mul_ne_zero (neg_ne_zero.mpr hτ) hQN
  have hb : (a * Q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hQ) (pow_ne_zero N (inv_ne_zero hQ))
  have hc : (a * q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hq) (pow_ne_zero N (inv_ne_zero hQ))
  have he : (-a * q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq)
      (pow_ne_zero N (inv_ne_zero hQ))
  have hd := centeredReciprocalParameter_eq q τ N hq hτ
  unfold centeredWatsonEightPhiTerm centeredHomogeneousEightPhiTerm
  dsimp only
  rw [hd]
  exact watsonStandardEightPhiTerm_eq_homogeneous
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-a * q) * Q⁻¹ ^ N) t (2 * N)
    (Int.toNat ((N : ℤ) + j)) hb hc he ht

/-- Exact termwise identification for the centered `4phi3` coefficient.
The Bailey parameter is nonzero because both `a` and `q` are nonzero. -/
theorem centeredWatsonFourPhiTerm_eq_homogeneous
    (a q τ : ℂ) (N : ℕ) (j : ℤ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hτ : τ ≠ 0) :
    centeredWatsonFourPhiTerm a q τ N j =
      centeredHomogeneousFourPhiTerm a q τ N j := by
  let Q := q ^ 2
  let A := a ^ 2 * Q
  let t := centeredHomogeneousParameter q τ N
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have ht : t ≠ 0 := by
    dsimp [t, centeredHomogeneousParameter, Q]
    exact mul_ne_zero (neg_ne_zero.mpr hτ) hQN
  have hA : A * Q⁻¹ ^ (2 * N) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hQ)
      (pow_ne_zero (2 * N) (inv_ne_zero hQ))
  have hd := centeredReciprocalParameter_eq q τ N hq hτ
  unfold centeredWatsonFourPhiTerm centeredHomogeneousFourPhiTerm
  dsimp only
  rw [hd]
  exact watsonStandardFourPhiTerm_eq_homogeneous
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-a * q) * Q⁻¹ ^ N) t (2 * N)
    (Int.toNat ((N : ℤ) + j)) hA ht

/-- Exact identification of the centered finite-product prefactor on the
punctured `tau`-plane. -/
theorem centeredWatsonPrefactor_eq_homogeneous
    (a q τ : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hτ : τ ≠ 0) :
    let Q := q ^ 2
    let A := a ^ 2 * Q
    watsonStandardPrefactor
        (A * Q⁻¹ ^ (2 * N)) Q
        ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) =
      centeredHomogeneousPrefactor a q τ N := by
  dsimp only
  let Q := q ^ 2
  let A := a ^ 2 * Q
  let t := centeredHomogeneousParameter q τ N
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have ht : t ≠ 0 := by
    dsimp [t, centeredHomogeneousParameter, Q]
    exact mul_ne_zero (neg_ne_zero.mpr hτ) hQN
  have he : (-a * q) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq)
      (pow_ne_zero N (inv_ne_zero hQ))
  have hd := centeredReciprocalParameter_eq q τ N hq hτ
  rw [hd]
  unfold centeredHomogeneousPrefactor
  dsimp only
  exact watsonStandardPrefactor_eq_homogeneous
    (A * Q⁻¹ ^ (2 * N)) Q ((-a * q) * Q⁻¹ ^ N)
    t (2 * N) he ht

/-! ## The finite homogeneous identity off the endpoint -/

/-- The complete centered `8phi7` sum in homogeneous coordinates. -/
noncomputable def finiteHomogeneousEightPhiSum
    (a q τ : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      centeredHomogeneousEightPhiTerm a q τ N (n : ℤ)) +
    ∑ m ∈ Finset.range N,
      centeredHomogeneousEightPhiTerm a q τ N (Int.negSucc m)

/-- The complete centered `4phi3` sum in homogeneous coordinates. -/
noncomputable def finiteHomogeneousFourPhiSum
    (a q τ : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      centeredHomogeneousFourPhiTerm a q τ N (n : ℤ)) +
    ∑ m ∈ Finset.range N,
      centeredHomogeneousFourPhiTerm a q τ N (Int.negSucc m)

/-- On every regular nonzero source parameter, the specialized terminating
Watson transformation is exactly the homogeneous finite identity.  This is
the punctured-neighborhood equality from which the polynomial endpoint will
be obtained by continuity. -/
theorem finiteWatsonHomogeneousIdentity
    (a q τ : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hτ : τ ≠ 0)
    (hreg : let Q := q ^ 2
      let A := a ^ 2 * Q
      WatsonFiniteRegular
        (A * Q⁻¹ ^ (2 * N)) Q
        ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
        ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    finiteHomogeneousEightPhiSum a q τ N =
      centeredHomogeneousPrefactor a q τ N *
        finiteHomogeneousFourPhiSum a q τ N := by
  have hfinite := finiteWatsonCenteredIdentity a q τ N hreg
  dsimp only at hfinite
  unfold finiteHomogeneousEightPhiSum finiteHomogeneousFourPhiSum
  have hpref := centeredWatsonPrefactor_eq_homogeneous
    a q τ N ha hq hτ
  dsimp only at hpref
  rw [hpref] at hfinite
  simpa only [centeredWatsonEightPhiTerm_eq_homogeneous
      a q τ N _ ha hq hτ,
    centeredWatsonFourPhiTerm_eq_homogeneous
      a q τ N _ ha hq hτ] using hfinite

/-! ## Abstract transfer to `tau=0` -/

/-- The exact regularity predicate for the conventional Entry 3.4.2 Watson
specialization at a fixed nonzero `tau`.  Naming it keeps the eventual
regularity problem separate from the homogeneous finite algebra. -/
def SpecializedWatsonRegularAt
    (a q : ℂ) (N : ℕ) (τ : ℂ) : Prop :=
  let Q := q ^ 2
  let A := a ^ 2 * Q
  WatsonFiniteRegular
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)

/-- A sequence of regular nonzero conventional parameters transfers the
finite homogeneous Watson identity to `tau=0`.  The three continuity
hypotheses concern explicit finite products only; subsequent lemmas can
discharge them from endpoint denominator data without reopening Watson's
transformation or assigning a value to its reciprocal parameter at zero. -/
theorem finiteWatsonHomogeneousIdentity_zero_of_eventually_regular
    (a q : ℂ) (N : ℕ) (u : ℕ → ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0)
    (hu : Tendsto u Filter.atTop (nhds 0))
    (hregular : ∀ᶠ M in Filter.atTop,
      u M ≠ 0 ∧ SpecializedWatsonRegularAt a q N (u M))
    (height : ContinuousAt
      (fun τ : ℂ => finiteHomogeneousEightPhiSum a q τ N) 0)
    (hprefactor : ContinuousAt
      (fun τ : ℂ => centeredHomogeneousPrefactor a q τ N) 0)
    (hfour : ContinuousAt
      (fun τ : ℂ => finiteHomogeneousFourPhiSum a q τ N) 0) :
    finiteHomogeneousEightPhiSum a q 0 N =
      centeredHomogeneousPrefactor a q 0 N *
        finiteHomogeneousFourPhiSum a q 0 N := by
  have heq : ∀ᶠ M in Filter.atTop,
      finiteHomogeneousEightPhiSum a q (u M) N =
        centeredHomogeneousPrefactor a q (u M) N *
          finiteHomogeneousFourPhiSum a q (u M) N := by
    filter_upwards [hregular] with M hM
    exact finiteWatsonHomogeneousIdentity
      a q (u M) N ha hq hM.1 hM.2
  have heq' : ∀ᶠ M in Filter.atTop,
      centeredHomogeneousPrefactor a q (u M) N *
          finiteHomogeneousFourPhiSum a q (u M) N =
        finiteHomogeneousEightPhiSum a q (u M) N :=
    heq.mono fun _ hM => hM.symm
  have hrhs := (hprefactor.tendsto.comp hu).mul (hfour.tendsto.comp hu)
  exact tendsto_nhds_unique (height.tendsto.comp hu) (hrhs.congr' heq')

end RNotes.PartII.Chapter03.Entry_3_4_2


