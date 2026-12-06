-- Prove2me | Definitions.hex_73.hex_c1.Def_RNotes_PartII_Chapter03_Entry_3_4_1_FinitePrefactor
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_FinitePrefactor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:48:38.123947+00:00
-- url     : https://prove2.me/theorems/73c1f11d-e0f1-50c2-9b3c-167bb122f4ac
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_FinitePrefactor
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_FinitePrefactor` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_FinitePrefactor of the rnote repository at 10f18208.

import Definitions.hex_bc.hex_6f.Def_RNotes_PartII_Chapter03_Entry_3_4_1_FiniteAssembly

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: finite central-prefactor normalization

The centered Watson identity still contains its conventional product
prefactor and one central coefficient on each side.  This module normalizes
that finite product algebra.  The target orientation is

`WatsonPrefactor * central4 * finiteBaileyPrefactorCore = central8`.

Thus the final fixed-radius deformation identity will place
`finiteBaileyPrefactorCore` beside the right block, matching its homogeneous
limit.  The main algebra is first proved in cross-multiplied form, without
cancelling a finite q-Pochhammer factor.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open RNotes.Foundation.FiniteWatson

/-! ## Raw numerator and denominator atoms -/

/-- Raw numerator of Watson's terminating prefactor after the Entry 3.4.1
substitution, with base `Q=q^2` and central parameter `A=a^2`.  It is kept
separate from the denominator so the later central normalization can be
proved after cross multiplication, without assuming either endpoint product
is nonzero. -/
noncomputable def finiteCauchyWatsonPrefactorNum
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  Upstream.finiteQPoch (A * Q * Q⁻¹ ^ (2 * N)) Q (2 * N) *
    Upstream.finiteQPoch (-a * q * t) Q (2 * N)

/-- Raw denominator paired with `finiteCauchyWatsonPrefactorNum`.  Its two
length-`2N` products are left unsimplified because their midpoint split
supplies exactly the centered denominator factors used by the Cauchy
reindexing. -/
noncomputable def finiteCauchyWatsonPrefactorDen
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  Upstream.finiteQPoch (A * t * Q * Q⁻¹ ^ N) Q (2 * N) *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q (2 * N)

/-- Numerator of the finite Bailey correction that transports the centered
`4phi3` coefficient to the centered square-root-free `8phi7` coefficient.
These four q-Pochhammer families are the surviving finite products after the
Entry 3.4.1 specialization; their grouping fixes the orientation needed by
the later homogeneous limit. -/
noncomputable def finiteBaileyPrefactorCoreNum
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  Upstream.finiteQPoch (q / a) Q N *
    Upstream.finiteQPoch (Q / a) Q N *
    Upstream.finiteQPoch (A * Q * t) Q N *
    Upstream.finiteQPoch (-a * q) Q N

/-- Denominator of the same finite Bailey correction.  Keeping its four
families as one raw atom exposes the exact cancellation pattern in the
cross-multiplied prefactor theorem while retaining every singular locus. -/
noncomputable def finiteBaileyPrefactorCoreDen
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  Upstream.finiteQPoch (A * Q) Q N *
    Upstream.finiteQPoch (Q / A) Q N *
    Upstream.finiteQPoch q Q N *
    Upstream.finiteQPoch (-a * q * t) Q N

/-- The finite Bailey core is definitionally the quotient of its two raw
atoms.  This is bookkeeping rather than a q-series identity: it merely names
the factors that participate in the cancellation-free central algebra. -/
theorem finiteBaileyPrefactorCore_eq_raw
    (a q t : ℂ) (N : ℕ) :
    finiteBaileyPrefactorCore a q t N =
      finiteBaileyPrefactorCoreNum a q t N /
        finiteBaileyPrefactorCoreDen a q t N := by
  rfl

/-- After the radius-dependent Entry 3.4.1 substitution, the conventional
Watson prefactor is the quotient of the explicit raw atoms above.  The proof
only evaluates the four scalar parameter expressions inside the finite
products; it neither invokes a q-series transformation nor cancels a finite
q-Pochhammer factor. -/
theorem specializedWatsonPrefactor_eq_raw
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    let Q := q ^ 2
    watsonStandardPrefactor
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) =
      finiteCauchyWatsonPrefactorNum a q t N /
        finiteCauchyWatsonPrefactorDen a q t N := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  unfold watsonStandardPrefactor finiteCauchyWatsonPrefactorNum
    finiteCauchyWatsonPrefactorDen
  dsimp only
  have hnum :
      a ^ 2 * Q⁻¹ ^ (2 * N) * Q /
          ((1 / t) * Q⁻¹ ^ N * ((-a * q) * Q⁻¹ ^ N)) =
        -a * q * t := by
    rw [show Q⁻¹ ^ (2 * N) = (Q⁻¹ ^ N) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    field_simp [ha, hQ, ht]
    dsimp [Q]
  have hden₀ :
      a ^ 2 * Q⁻¹ ^ (2 * N) * Q / ((1 / t) * Q⁻¹ ^ N) =
        a ^ 2 * t * Q * Q⁻¹ ^ N := by
    rw [show Q⁻¹ ^ (2 * N) = (Q⁻¹ ^ N) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    field_simp [hQ, ht]
  have hden₁ :
      a ^ 2 * Q⁻¹ ^ (2 * N) * Q / ((-a * q) * Q⁻¹ ^ N) =
        (-a * q) * Q⁻¹ ^ N := by
    rw [show Q⁻¹ ^ (2 * N) = (Q⁻¹ ^ N) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    field_simp [ha, hq, hQ]
    dsimp [Q]
  rw [hnum, hden₀, hden₁]
  simp only [Q, mul_assoc, mul_left_comm, mul_comm]

/-! ## The reciprocal central telescope -/

/-- Finite q-Pochhammer telescope underlying the reciprocal central
coefficient.  Two parameter-shift identities move the pair with parameters
`Q/A` and `Q^(N+1)/A` to the reversed pair `1/A` and `Q^N/A`; the two exposed
linear endpoints then match.  The statement is polynomial in the displayed
finite products and therefore remains valid when an endpoint vanishes. -/
theorem finiteCentralReciprocalTelescope
    (A Q : ℂ) (N : ℕ) (hA : A ≠ 0) :
    (A - 1) * Upstream.finiteQPoch (Q / A) Q N *
        Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N =
      (A - Q ^ (2 * N)) *
        Upstream.finiteQPoch (1 / A) Q N *
        Upstream.finiteQPoch (Q ^ N / A) Q N := by
  have h₀ := finiteQPoch_parameter_shift (1 / A) Q N
  have hN := finiteQPoch_parameter_shift (Q ^ N / A) Q N
  have hs₀ : (1 / A) * Q = Q / A := by ring
  have hsN : (Q ^ N / A) * Q = Q ^ (N + 1) / A := by
    rw [pow_succ]
    ring
  have heN : (Q ^ N / A) * Q ^ N = Q ^ (2 * N) / A := by
    rw [div_eq_mul_inv, show Q ^ N * A⁻¹ * Q ^ N =
      (Q ^ N * Q ^ N) * A⁻¹ by ring, ← pow_add]
    congr 2
    omega
  rw [hs₀] at h₀
  rw [hsN, heN] at hN
  have h₀' :
      (A - 1) * Upstream.finiteQPoch (Q / A) Q N =
        (A - Q ^ N) * Upstream.finiteQPoch (1 / A) Q N := by
    have h := congrArg (fun z : ℂ => A * z) h₀
    field_simp [hA] at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have hN' :
      (A - Q ^ N) * Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N =
        (A - Q ^ (2 * N)) *
          Upstream.finiteQPoch (Q ^ N / A) Q N := by
    have h := congrArg (fun z : ℂ => A * z) hN
    field_simp [hA] at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  calc
    (A - 1) * Upstream.finiteQPoch (Q / A) Q N *
          Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N =
        ((A - Q ^ N) * Upstream.finiteQPoch (1 / A) Q N) *
          Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N := by rw [h₀']
    _ = Upstream.finiteQPoch (1 / A) Q N *
          ((A - Q ^ N) *
            Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N) := by ring
    _ = Upstream.finiteQPoch (1 / A) Q N *
          ((A - Q ^ (2 * N)) *
            Upstream.finiteQPoch (Q ^ N / A) Q N) := by rw [hN']
    _ = _ := by ring

/-- The reciprocal telescope rewritten with the centered very-well-poised
linear factor `1-A*Q^(-2N)`.  The radius reversal contributes exactly the
residual scalar `Q^(-2N)`.  This cleared form is the one consumed by the
central prefactor assembly before quotient regularity is introduced. -/
theorem finiteCentralReciprocalVwp_cleared
    (A Q : ℂ) (N : ℕ) (hA : A ≠ 0) (hQ : Q ≠ 0) :
    (1 - A * Q⁻¹ ^ (2 * N)) *
        Upstream.finiteQPoch (Q ^ N / A) Q N *
        Upstream.finiteQPoch (1 / A) Q N =
      Q⁻¹ ^ (2 * N) * (1 - A) *
        Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N *
        Upstream.finiteQPoch (Q / A) Q N := by
  have htel := finiteCentralReciprocalTelescope A Q N hA
  have hc : Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ)]
  calc
    (1 - A * Q⁻¹ ^ (2 * N)) *
          Upstream.finiteQPoch (Q ^ N / A) Q N *
          Upstream.finiteQPoch (1 / A) Q N =
        -Q⁻¹ ^ (2 * N) *
          ((A - Q ^ (2 * N)) *
            Upstream.finiteQPoch (1 / A) Q N *
            Upstream.finiteQPoch (Q ^ N / A) Q N) := by
      rw [show 1 = Q⁻¹ ^ (2 * N) * Q ^ (2 * N) by rw [hc]]
      ring
    _ = -Q⁻¹ ^ (2 * N) *
          ((A - 1) * Upstream.finiteQPoch (Q / A) Q N *
            Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N) := by
      rw [← htel]
    _ = _ := by ring

/-! ## Splitting and reversing the central products -/

/-- Split both length-`2N` numerator products into length-`N` blocks at the
Cauchy center.  Finite-product concatenation and the `Q=q^2` midpoint shift
expose the two products that must later be reversed; no Watson transformation
is used in this coordinate change. -/
theorem finiteCauchyWatsonPrefactorNum_split
    (a q t : ℂ) (N : ℕ) (hq : q ≠ 0) :
    let Q := q ^ 2
    let A := a ^ 2
    finiteCauchyWatsonPrefactorNum a q t N =
      (Upstream.finiteQPoch (A * Q * Q⁻¹ ^ (2 * N)) Q N *
        Upstream.finiteQPoch (A * Q * Q⁻¹ ^ N) Q N) *
      (Upstream.finiteQPoch (-a * q * t) Q N *
        Upstream.finiteQPoch ((-a * q * t) * Q ^ N) Q N) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hc : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hs : (A * Q * Q⁻¹ ^ (2 * N)) * Q ^ N =
      A * Q * Q⁻¹ ^ N := by
    rw [show 2 * N = N + N by omega, pow_add]
    calc
      A * Q * (Q⁻¹ ^ N * Q⁻¹ ^ N) * Q ^ N =
          A * Q * Q⁻¹ ^ N * (Q⁻¹ ^ N * Q ^ N) := by ring
      _ = A * Q * Q⁻¹ ^ N := by rw [hc]; ring
  have h₀ := finiteQPoch_add (A * Q * Q⁻¹ ^ (2 * N)) Q N N
  have h₁ := finiteQPoch_add (-a * q * t) Q N N
  rw [show N + N = 2 * N by omega, hs] at h₀
  rw [show N + N = 2 * N by omega] at h₁
  unfold finiteCauchyWatsonPrefactorNum
  dsimp only
  rw [h₀, h₁]

/-- The matching midpoint split of the prefactor denominator.  Its four
length-`N` blocks are already common factors on the two sides of the final
central identity, so they will stay opaque during the reversal algebra. -/
theorem finiteCauchyWatsonPrefactorDen_split
    (a q t : ℂ) (N : ℕ) (hq : q ≠ 0) :
    let Q := q ^ 2
    let A := a ^ 2
    finiteCauchyWatsonPrefactorDen a q t N =
      (Upstream.finiteQPoch (A * t * Q * Q⁻¹ ^ N) Q N *
        Upstream.finiteQPoch (A * t * Q) Q N) *
      (Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q N *
        Upstream.finiteQPoch (-a * q) Q N) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hc : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hs₀ : (A * t * Q * Q⁻¹ ^ N) * Q ^ N = A * t * Q := by
    rw [show A * t * Q * Q⁻¹ ^ N * Q ^ N =
      A * t * Q * (Q⁻¹ ^ N * Q ^ N) by ring, hc, mul_one]
  have hs₁ : ((-a * q) * Q⁻¹ ^ N) * Q ^ N = -a * q := by
    rw [mul_assoc, hc, mul_one]
  have h₀ := finiteQPoch_add (A * t * Q * Q⁻¹ ^ N) Q N N
  have h₁ := finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q N N
  rw [show N + N = 2 * N by omega, hs₀] at h₀
  rw [show N + N = 2 * N by omega, hs₁] at h₁
  unfold finiteCauchyWatsonPrefactorDen
  dsimp only
  rw [h₀, h₁]

/-! ## Reversal API for the central products

These lemmas are the finite analogue of replacing a negative-index
q-Pochhammer symbol by a positive-index product.  Every extracted sign,
triangular power, and reflected parameter remains explicit: those scalars are
later checked together by `finiteCentralScalarBalance`, preventing a hidden
sign or radius-power normalization from entering the source identity. -/

/-- Reversal of a product whose parameter is two radii behind the center.
After extracting one inverse radius into the reversal base, the reflected
parameter is `Q^(N+1)/x`. -/
theorem finiteQPoch_reverse_double_radius
    (x Q : ℂ) (N : ℕ) (hx : x ≠ 0) (hQ : Q ≠ 0) :
    Upstream.finiteQPoch (x * Q⁻¹ ^ (2 * N)) Q N =
      (-(x * Q⁻¹ ^ N)) ^ N *
        Q⁻¹ ^ (N * (N + 1) / 2) *
        Upstream.finiteQPoch (Q ^ (N + 1) / x) Q N := by
  have hfactor : x * Q⁻¹ ^ (2 * N) =
      (x * Q⁻¹ ^ N) * Q⁻¹ ^ N := by
    rw [show 2 * N = N + N by omega, pow_add]
    ring
  have hxN : x * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hx (pow_ne_zero N (inv_ne_zero hQ))
  have hparam : Q / (x * Q⁻¹ ^ N) = Q ^ (N + 1) / x := by
    field_simp [hx, hQ]
    rw [pow_succ']
    rw [show (1 / Q) ^ N = (Q ^ N)⁻¹ by rw [one_div, inv_pow],
      show (Q ^ N)⁻¹ * (Q * Q ^ N) =
        Q * ((Q ^ N)⁻¹ * Q ^ N) by ring,
      inv_mul_cancel₀ (pow_ne_zero N hQ), mul_one]
  rw [hfactor, finiteQPoch_reverse (x * Q⁻¹ ^ N) Q hxN hQ N]
  rw [hparam]

/-- First double-radius reversal used by the Watson-prefactor numerator.
The input parameter is `A*Q`, so the reflected product begins at `Q^N/A`. -/
theorem finiteCentralReverse_AQ_double
    (A Q : ℂ) (N : ℕ) (hA : A ≠ 0) (hQ : Q ≠ 0) :
    Upstream.finiteQPoch (A * Q * Q⁻¹ ^ (2 * N)) Q N =
      (-(A * Q * Q⁻¹ ^ N)) ^ N *
        Q⁻¹ ^ (N * (N + 1) / 2) *
        Upstream.finiteQPoch (Q ^ N / A) Q N := by
  rw [finiteQPoch_reverse_double_radius (A * Q) Q N
    (mul_ne_zero hA hQ) hQ]
  have hparam : Q ^ (N + 1) / (A * Q) = Q ^ N / A := by
    field_simp [hA, hQ]
    rw [pow_succ']
  rw [hparam]

/-- Double-radius reversal of the central upper `A` product. -/
theorem finiteCentralReverse_A_double
    (A Q : ℂ) (N : ℕ) (hA : A ≠ 0) (hQ : Q ≠ 0) :
    Upstream.finiteQPoch (A * Q⁻¹ ^ (2 * N)) Q N =
      (-(A * Q⁻¹ ^ N)) ^ N *
        Q⁻¹ ^ (N * (N + 1) / 2) *
        Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N :=
  finiteQPoch_reverse_double_radius A Q N hA hQ

/-- Double-radius reversal of the reciprocal `-q/(a*t)` product.  The
identity `Q=q^2` turns its reflected parameter into `-a*t*q*Q^N`. -/
theorem finiteCentralReverse_reciprocal
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    let Q := q ^ 2
    Upstream.finiteQPoch ((-q / (a * t)) * Q⁻¹ ^ (2 * N)) Q N =
      (-((-q / (a * t)) * Q⁻¹ ^ N)) ^ N *
        Q⁻¹ ^ (N * (N + 1) / 2) *
        Upstream.finiteQPoch (-a * t * q * Q ^ N) Q N := by
  let Q : ℂ := q ^ 2
  dsimp only
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hx : -q / (a * t) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hq) (mul_ne_zero ha ht)
  rw [finiteQPoch_reverse_double_radius (-q / (a * t)) Q N hx hQ]
  have hparam : Q ^ (N + 1) / (-q / (a * t)) =
      -a * t * q * Q ^ N := by
    dsimp [Q]
    field_simp [ha, hq, ht]
    ring
  rw [hparam]

/-! ## Scalar balance after the six central reversals -/

/-- Scalar residue of the complete central reversal.  The left side contains
the two reversed Watson-prefactor products, the `4phi3` argument `Q^N`, and
the `Q^(-2N)` left by the very-well-poised reciprocal telescope.  The right
side contains the three reversed upper `8phi7` products, its conventional
argument, and the reversed reciprocal lower `4phi3` product.  Both sides
reduce to `a^(4N) q^(-4N^2)`; all signs and powers of `t` cancel. -/
theorem finiteCentralScalarBalance
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    let Q := q ^ 2
    let A := a ^ 2
    let R := Q⁻¹ ^ (N * (N + 1) / 2)
    ((-(A * Q * Q⁻¹ ^ N)) ^ N * R) *
        ((-(A * Q)) ^ N * R) * Q ^ N * Q⁻¹ ^ (2 * N) =
      ((-(A * Q⁻¹ ^ N)) ^ N * R) *
        ((-(a * q)) ^ N * R) * ((-a) ^ N * R) *
        (-a * t * Q ^ (2 * N + 1)) ^ N *
        ((-((-q / (a * t)) * Q⁻¹ ^ N)) ^ N * R) := by
  dsimp only
  have hdiv : 2 ∣ N * (N + 1) :=
    (even_iff_two_dvd.mp (Nat.even_mul_succ_self N))
  have htri : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
    Nat.mul_div_cancel' hdiv
  have htri4 : (N * (N + 1) / 2) * 4 = 2 * (N * (N + 1)) := by
    calc
      (N * (N + 1) / 2) * 4 =
          (2 * (N * (N + 1) / 2)) * 2 := by ring
      _ = (N * (N + 1)) * 2 := by rw [htri]
      _ = 2 * (N * (N + 1)) := by ring
  have htri4' : (N + N ^ 2) / 2 * 4 = 2 * (N + N ^ 2) := by
    rw [show N + N ^ 2 = N * (N + 1) by ring]
    exact htri4
  have hsign2 : (-1 : ℂ) ^ (N * 2) = 1 := by
    rw [show N * 2 = 2 * N by omega, pow_mul]
    norm_num
  have hsign4 : (-1 : ℂ) ^ (N * 4) = 1 := by
    rw [show N * 4 = 4 * N by omega, pow_mul]
    norm_num
  field_simp [ha, hq, ht]
  ring_nf
  simp only [inv_pow]
  field_simp [ha, hq, ht]
  rw [htri4', hsign2, hsign4]
  ring_nf

/-! ## Cancellation-free central prefactor assembly

The midpoint splits expose six products whose parameters lie one or two
radii behind the center.  Reversing those products makes every remaining
q-Pochhammer factor identical on the two sides.  Two small residues remain:
the reciprocal endpoint telescope and a scalar monomial.  Keeping those
residues as separate lemmas prevents the final proof from cancelling any
finite product, including products that vanish on a singular parameter
locus. -/

/-- Cross-multiplied normalization of all central factors in the finite
Watson identity.  The proof reverses exactly six centered products, uses the
very-well-poised endpoint telescope once, and finishes with
`finiteCentralScalarBalance`; all other finite q-Pochhammer products are
opaque common factors.  This is the polynomial identity from which the
regular-locus quotient normalization is recovered. -/
theorem finiteCentralPrefactor_cleared
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    finiteCauchyWatsonPrefactorNum a q t N *
          entryCauchyFourRawNum a q t N N *
          finiteBaileyPrefactorCoreNum a q t N *
          entryCauchyEightRawDen a q t N N =
      entryCauchyEightRawNum a q t N N *
          finiteCauchyWatsonPrefactorDen a q t N *
          entryCauchyFourRawDen a q t N N *
          finiteBaileyPrefactorCoreDen a q t N := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hAQ : A * Q ≠ 0 := mul_ne_zero hA hQ
  have haq : a * q ≠ 0 := mul_ne_zero ha hq
  have hrevAQ := finiteCentralReverse_AQ_double A Q N hA hQ
  have hrevA := finiteCentralReverse_A_double A Q N hA hQ
  have hrevAQcenter := finiteQPoch_reverse (A * Q) Q hAQ hQ N
  have hrevAq := finiteQPoch_reverse (a * q) Q haq hQ N
  have hrevAcenter := finiteQPoch_reverse a Q ha hQ N
  have hrevRecip := finiteCentralReverse_reciprocal a q t N ha hq ht
  have hQAQ : Q / (A * Q) = 1 / A := by field_simp [hA, hQ]
  have hQaq : Q / (a * q) = q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  rw [hQAQ] at hrevAQcenter
  rw [hQaq] at hrevAq
  have hcenter :
      1 - A * Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 - A := by
    rw [show A * Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = A by
      rw [show A * Q⁻¹ ^ (2 * N) * Q ^ (2 * N) =
          A * (Q⁻¹ ^ (2 * N) * Q ^ (2 * N)) by ring,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ), mul_one]]
  have hendpoint := finiteCentralReciprocalVwp_cleared A Q N hA hQ
  have hscalar := finiteCentralScalarBalance a q t N ha hq ht
  rw [finiteCauchyWatsonPrefactorNum_split a q t N hq,
    finiteCauchyWatsonPrefactorDen_split a q t N hq]
  unfold entryCauchyFourRawNum entryCauchyFourRawDen
    entryCauchyEightRawNum entryCauchyEightRawDen
    finiteBaileyPrefactorCoreNum finiteBaileyPrefactorCoreDen
  dsimp only
  rw [hrevAQ, hrevAQcenter, hrevA, hrevAq, hrevAcenter, hrevRecip,
    hcenter]
  simp only [show q ^ 2 = Q by rfl, show a ^ 2 = A by rfl]
  have hrecipParam : -a * t * q * Q ^ N = -a * q * t * Q ^ N := by ring
  rw [hrecipParam]
  let R : ℂ := Q⁻¹ ^ (N * (N + 1) / 2)
  let common : ℂ :=
    Upstream.finiteQPoch (-a * q * t) Q N *
      Upstream.finiteQPoch ((-a * q * t) * Q ^ N) Q N *
      Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q N *
      Upstream.finiteQPoch ((1 / t) * Q⁻¹ ^ N) Q N *
      Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q N ^ 2 *
      Upstream.finiteQPoch q Q N *
      Upstream.finiteQPoch Q Q N *
      Upstream.finiteQPoch (q / a) Q N ^ 2 *
      Upstream.finiteQPoch (Q / a) Q N *
      Upstream.finiteQPoch (A * Q * t) Q N *
      Upstream.finiteQPoch (-a * q) Q N *
      Upstream.finiteQPoch (A * Q) Q N *
      Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ N) Q N *
      Upstream.finiteQPoch ((A * Q * t) * Q⁻¹ ^ N) Q N *
      ((-(a * q)) ^ N * R)
  let leftScalar : ℂ :=
    ((-(A * Q * Q⁻¹ ^ N)) ^ N * R) *
      ((-(A * Q)) ^ N * R) * Q ^ N
  let rightScalar : ℂ :=
    ((-(A * Q⁻¹ ^ N)) ^ N * R) *
      ((-(a * q)) ^ N * R) * ((-a) ^ N * R) *
      (-a * t * Q ^ (2 * N + 1)) ^ N *
      ((-((-q / (a * t)) * Q⁻¹ ^ N)) ^ N * R)
  let leftEndpoint : ℂ :=
    (1 - A * Q⁻¹ ^ (2 * N)) *
      Upstream.finiteQPoch (Q ^ N / A) Q N *
      Upstream.finiteQPoch (1 / A) Q N
  let rightEndpoint : ℂ :=
    (1 - A) * Upstream.finiteQPoch (Q ^ (N + 1) / A) Q N *
      Upstream.finiteQPoch (Q / A) Q N
  have hcombined : leftScalar * leftEndpoint =
      rightScalar * rightEndpoint := by
    calc
      leftScalar * leftEndpoint =
          (leftScalar * Q⁻¹ ^ (2 * N)) * rightEndpoint := by
        dsimp [leftEndpoint, rightEndpoint]
        rw [hendpoint]
        ring
      _ = rightScalar * rightEndpoint := by
        dsimp [leftScalar, rightScalar, R]
        rw [hscalar]
  calc
    _ = common * (leftScalar * leftEndpoint) := by
      dsimp [common, leftScalar, leftEndpoint, R]
      ring
    _ = common * (rightScalar * rightEndpoint) := by rw [hcombined]
    _ = _ := by
      dsimp [common, rightScalar, rightEndpoint, R]
      ring_nf

/-! ## Quotient reconstruction and normalized finite Watson identity

The preceding theorem is valid even on singular finite-product loci.  To
return to the quotient notation used by Watson's transformation, this block
states every denominator that is actually divided by.  A final nonzero
central multiplier then allows the common centered coefficient to be removed
from the transformed finite-sum identity. -/

/-- Nonvanishing of an endpoint finite product propagates to every shifted
subproduct lying inside it.  This is the tail analogue of
`finiteQPoch_prefix_ne_zero_of_le` and follows by splitting first at the
shift and then at the requested subproduct length. -/
private theorem finiteQPoch_shifted_prefix_ne_zero
    (x Q : ℂ) {m n M : ℕ} (hmn : m + n ≤ M)
    (hM : Upstream.finiteQPoch x Q M ≠ 0) :
    Upstream.finiteQPoch (x * Q ^ m) Q n ≠ 0 := by
  have hpref := finiteQPoch_prefix_ne_zero_of_le x Q hmn hM
  intro hzero
  apply hpref
  rw [finiteQPoch_add, hzero, mul_zero]

private theorem inv_power_cancel (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    Q * Q⁻¹ ^ (n + 1) * Q ^ n = 1 := by
  rw [pow_succ]
  calc
    Q * (Q⁻¹ ^ n * Q⁻¹) * Q ^ n =
        (Q * Q⁻¹) * (Q ^ n * Q⁻¹ ^ n) := by ring
    _ = 1 := by
      rw [mul_inv_cancel₀ hQ, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero n hQ)]
      ring

/-- The specialized Watson endpoint package already contains the two lower
finite products that form the conventional prefactor denominator.  This
lemma extracts that consequence explicitly, so quotient reconstruction does
not ask for a duplicate regularity assumption. -/
theorem finiteCauchyWatsonPrefactorDen_ne_zero_of_watson
    (a q t : ℂ) (N : ℕ)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    finiteCauchyWatsonPrefactorDen a q t N ≠ 0 := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : Q ≠ 0 := hwatson.scalars.2.1
  dsimp only at hwatson
  rcases hwatson.lowerN with ⟨_hb, _hc, hd, he⟩
  have hdParam :
      (A * Q⁻¹ ^ (2 * N)) * Q / ((1 / t) * Q⁻¹ ^ N) =
        A * t * Q * Q⁻¹ ^ N := by
    rw [show Q⁻¹ ^ (2 * N) = (Q⁻¹ ^ N) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    field_simp [hQ, hwatson.scalars.2.2.2.2.1]
  have heParam :
      (A * Q⁻¹ ^ (2 * N)) * Q / ((-a * q) * Q⁻¹ ^ N) =
        (-a * q) * Q⁻¹ ^ N := by
    rw [show Q⁻¹ ^ (2 * N) = (Q⁻¹ ^ N) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    dsimp [A, Q]
    field_simp [hwatson.scalars.2.1, hwatson.scalars.2.2.1]
  change Upstream.finiteQPoch ((A * Q⁻¹ ^ (2 * N)) * Q /
    ((1 / t) * Q⁻¹ ^ N)) Q (2 * N) ≠ 0 at hd
  change Upstream.finiteQPoch ((A * Q⁻¹ ^ (2 * N)) * Q /
    ((-a * q) * Q⁻¹ ^ N)) Q (2 * N) ≠ 0 at he
  rw [hdParam] at hd
  rw [heParam] at he
  unfold finiteCauchyWatsonPrefactorDen
  dsimp only
  exact mul_ne_zero hd he

/-- The same Watson endpoint package supplies the four denominator families
of `finiteBaileyPrefactorCore`.  The ordinary `q` and `-a*q*t` products are
prefixes of the two balance products.  The `A*Q` and reciprocal `Q/A`
products are opposite shifted subproducts of the long very-well-poised
endpoint, with the latter obtained by finite reversal. -/
theorem finiteBaileyPrefactorCoreDen_ne_zero_of_watson
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    finiteBaileyPrefactorCoreDen a q t N ≠ 0 := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  dsimp only at hwatson
  rcases hwatson.balanceN1 with ⟨hbalanceQ, hbalanceT⟩
  have hparamQ :
      (a ^ 2 * Q⁻¹ ^ (2 * N)) * Q /
          (((a * q) * Q⁻¹ ^ N) * (a * Q⁻¹ ^ N)) = q := by
    dsimp [Q]
    field_simp [ha, hq]
    ring
  have hparamT :
      (a ^ 2 * Q⁻¹ ^ (2 * N)) * Q /
          (((1 / t) * Q⁻¹ ^ N) * ((-a * q) * Q⁻¹ ^ N)) =
        -a * q * t := by
    dsimp [Q]
    field_simp [ha, hq, ht]
    ring
  rw [hparamQ] at hbalanceQ
  rw [hparamT] at hbalanceT
  have hqN := finiteQPoch_prefix_ne_zero_of_le q Q
    (by omega : N ≤ 2 * N + 1) hbalanceQ
  have hminusN := finiteQPoch_prefix_ne_zero_of_le (-a * q * t) Q
    (by omega : N ≤ 2 * N + 1) hbalanceT
  have hlong :
      Upstream.finiteQPoch (A * Q * Q⁻¹ ^ (2 * N)) Q
        (4 * N + 1) ≠ 0 := by
    first | exact hwatson.aq2N1
          | (have hsimpa_aux := hwatson.aq2N1; simp only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hwatson.aq2N1; simp only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta A; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta Q; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta mul_assoc; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta mul_comm; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta mul_left_comm; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1
  have hcenterParam :
      (A * Q * Q⁻¹ ^ (2 * N)) * Q ^ (2 * N) = A * Q := by
    rw [show A * Q * Q⁻¹ ^ (2 * N) * Q ^ (2 * N) =
      A * Q * (Q⁻¹ ^ (2 * N) * Q ^ (2 * N)) by ring,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ), mul_one]
  have hAQlong := finiteQPoch_shifted_prefix_ne_zero
    (A * Q * Q⁻¹ ^ (2 * N)) Q
    (m := 2 * N) (n := 2 * N + 1) (M := 4 * N + 1)
    (by omega) hlong
  rw [hcenterParam] at hAQlong
  have hAQN := finiteQPoch_prefix_ne_zero_of_le (A * Q) Q
    (by omega : N ≤ 2 * N + 1) hAQlong
  have hQAN : Upstream.finiteQPoch (Q / A) Q N ≠ 0 := by
    cases N with
    | zero => simp [Upstream.finiteQPoch]
    | succ n =>
        have hshift := finiteQPoch_shifted_prefix_ne_zero
          (A * Q * Q⁻¹ ^ (2 * (n + 1))) Q
          (m := n) (n := n + 1) (M := 4 * (n + 1) + 1)
          (by omega) hlong
        have hshiftParam :
            (A * Q * Q⁻¹ ^ (2 * (n + 1))) * Q ^ n =
              A * Q⁻¹ ^ (n + 1) := by
          rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega,
            pow_add]
          have hcancel := inv_power_cancel Q hQ n
          rw [show A * Q * (Q⁻¹ ^ (n + 1) * Q⁻¹ ^ (n + 1)) * Q ^ n =
            A * Q⁻¹ ^ (n + 1) *
              (Q * Q⁻¹ ^ (n + 1) * Q ^ n) by ring,
            hcancel, mul_one]
        rw [hshiftParam] at hshift
        have hrev := finiteQPoch_reverse A Q hA hQ (n + 1)
        rw [hrev] at hshift
        exact right_ne_zero_of_mul hshift
  unfold finiteBaileyPrefactorCoreDen
  dsimp only
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hAQN hQAN) hqN) hminusN

/-- The long very-well-poised endpoint and the second balance endpoint also
make the specialized Watson-prefactor numerator nonzero.  These are exactly
the two length-`2N` prefixes appearing in the raw numerator definition. -/
theorem finiteCauchyWatsonPrefactorNum_ne_zero_of_watson
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    finiteCauchyWatsonPrefactorNum a q t N ≠ 0 := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  dsimp only at hwatson
  have hlong :
      Upstream.finiteQPoch (A * Q * Q⁻¹ ^ (2 * N)) Q
        (4 * N + 1) ≠ 0 := by
    first | exact hwatson.aq2N1
          | (have hsimpa_aux := hwatson.aq2N1; simp only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hwatson.aq2N1; simp only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta A; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta Q; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta mul_assoc; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta mul_comm; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | (delta mul_left_comm; simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1)
          | simpa only [A, Q, show 2 * (2 * N) + 1 = 4 * N + 1 by omega, mul_assoc, mul_comm, mul_left_comm] using hwatson.aq2N1
  have hfirst := finiteQPoch_prefix_ne_zero_of_le
    (A * Q * Q⁻¹ ^ (2 * N)) Q
    (by omega : 2 * N ≤ 4 * N + 1) hlong
  have hsecond := hwatson.balanceN1.2
  have hsecondParam :
      (a ^ 2 * Q⁻¹ ^ (2 * N)) * Q /
          (((1 / t) * Q⁻¹ ^ N) * ((-a * q) * Q⁻¹ ^ N)) =
        -a * q * t := by
    dsimp [Q]
    field_simp [ha, hq, ht]
    ring
  rw [hsecondParam] at hsecond
  have hsecondPrefix := finiteQPoch_prefix_ne_zero_of_le (-a * q * t) Q
    (by omega : 2 * N ≤ 2 * N + 1) hsecond
  unfold finiteCauchyWatsonPrefactorNum
  dsimp only
  exact mul_ne_zero hfirst hsecondPrefix

/-- The specialized central `4phi3` numerator is nonzero under Watson's
endpoint package.  Three factors are direct endpoint prefixes; the
terminating factor `(Q^(-2N);Q)_N` is obtained by reversing the final
length-`N` tail of `(Q;Q)_(2N)`. -/
theorem entryCauchyFourRawNum_center_ne_zero_of_watson
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    entryCauchyFourRawNum a q t N N ≠ 0 := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  dsimp only at hwatson
  rcases hwatson.upperN with ⟨_hb, _hc, hd, he⟩
  have hdN := finiteQPoch_prefix_ne_zero_of_le
    ((1 / t) * Q⁻¹ ^ N) Q (by omega : N ≤ 2 * N) hd
  have heN := finiteQPoch_prefix_ne_zero_of_le
    ((-a * q) * Q⁻¹ ^ N) Q (by omega : N ≤ 2 * N) he
  have hbalanceQ := hwatson.balanceN1.1
  have hbalanceParam :
      (a ^ 2 * Q⁻¹ ^ (2 * N)) * Q /
          (((a * q) * Q⁻¹ ^ N) * (a * Q⁻¹ ^ N)) = q := by
    dsimp [Q]
    field_simp [ha, hq]
    ring
  rw [hbalanceParam] at hbalanceQ
  have hqN := finiteQPoch_prefix_ne_zero_of_le q Q
    (by omega : N ≤ 2 * N + 1) hbalanceQ
  have htail := finiteQPoch_shifted_prefix_ne_zero Q Q
    (m := N) (n := N) (M := 2 * N) (by omega) hwatson.qN
  have htailParam : Q * Q ^ N = Q ^ (N + 1) := by rw [pow_succ']
  rw [htailParam] at htail
  have hx : Q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hQ)
  have hrev := finiteQPoch_reverse (Q⁻¹ ^ N) Q hx hQ N
  have hleftParam : (Q⁻¹ ^ N) * Q⁻¹ ^ N = Q⁻¹ ^ (2 * N) := by
    rw [← pow_add]
    congr 1
    omega
  have hrightParam : Q / Q⁻¹ ^ N = Q ^ (N + 1) := by
    rw [div_eq_mul_inv, ← inv_pow, inv_inv, ← pow_succ']
  rw [hleftParam, hrightParam] at hrev
  have hterm : Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q N ≠ 0 := by
    rw [hrev]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero N (neg_ne_zero.mpr hx))
        (pow_ne_zero (N * (N + 1) / 2) (inv_ne_zero hQ))) htail
  unfold entryCauchyFourRawNum
  dsimp only
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hterm hdN) heN) hqN)
    (pow_ne_zero N hQ)

/-- Watson regularity together with the centered quotient locus makes the
common multiplier `WatsonPrefactor * central4` nonzero.  This is the exact
cancellation fact required by the normalized finite transformation; it is
derived from endpoint products rather than added as an independent premise. -/
theorem finiteCentralMultiplier_ne_zero
    (a q t : ℂ) (N : ℕ)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N))
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    let Q := q ^ 2
    watsonStandardPrefactor
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        entryCauchyFourSourceTerm a q t N N ≠ 0 := by
  rcases hreg.scalars with ⟨ha, hq, ht⟩
  have hW := finiteCauchyWatsonPrefactorDen_ne_zero_of_watson
    a q t N hwatson
  have hF := hreg.fourRawDen N (by omega)
  have hWN := finiteCauchyWatsonPrefactorNum_ne_zero_of_watson
    a q t N ha hq ht hwatson
  have hFN := entryCauchyFourRawNum_center_ne_zero_of_watson
    a q t N ha hq hwatson
  dsimp only
  rw [specializedWatsonPrefactor_eq_raw a q t N ha hq ht,
    entryCauchyFourSourceTerm_eq_raw a q t N N ha hq ht]
  exact mul_ne_zero (div_ne_zero hWN hW) (div_ne_zero hFN hF)

/-- On the displayed regular locus, the raw central identity is exactly the
quotient relation
`WatsonPrefactor * central4 * finiteBaileyPrefactorCore = central8`.
Only the four named denominator atoms are cancelled; the mathematical input
is entirely `finiteCentralPrefactor_cleared`. -/
theorem finiteCentralPrefactor_quotient
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hW : finiteCauchyWatsonPrefactorDen a q t N ≠ 0)
    (hF : entryCauchyFourRawDen a q t N N ≠ 0)
    (hE : entryCauchyEightRawDen a q t N N ≠ 0)
    (hB : finiteBaileyPrefactorCoreDen a q t N ≠ 0) :
    finiteCauchyWatsonPrefactorNum a q t N /
          finiteCauchyWatsonPrefactorDen a q t N *
        (entryCauchyFourRawNum a q t N N /
          entryCauchyFourRawDen a q t N N) *
        (finiteBaileyPrefactorCoreNum a q t N /
          finiteBaileyPrefactorCoreDen a q t N) =
      entryCauchyEightRawNum a q t N N /
        entryCauchyEightRawDen a q t N N := by
  field_simp [hW, hF, hE, hB]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    finiteCentralPrefactor_cleared a q t N ha hq ht

/-- Source-coordinate form of the central prefactor normalization.  The
four raw quotient identifications are substituted without changing the
mathematics, yielding the exact central coefficients that occur in
`finiteWatsonDeformationIdentity`. -/
theorem finiteCentralPrefactor_identity
    (a q t : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hW : finiteCauchyWatsonPrefactorDen a q t N ≠ 0)
    (hF : entryCauchyFourRawDen a q t N N ≠ 0)
    (hE : entryCauchyEightRawDen a q t N N ≠ 0)
    (hB : finiteBaileyPrefactorCoreDen a q t N ≠ 0) :
    let Q := q ^ 2
    watsonStandardPrefactor
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        entryCauchyFourSourceTerm a q t N N *
        finiteBaileyPrefactorCore a q t N =
      entryCauchyEightSourceTerm a q t N N := by
  dsimp only
  rw [specializedWatsonPrefactor_eq_raw a q t N ha hq ht,
    entryCauchyFourSourceTerm_eq_raw a q t N N ha hq ht,
    finiteBaileyPrefactorCore_eq_raw,
    entryCauchyEightSourceTerm_eq_raw a q t N N ha hq ht]
  exact finiteCentralPrefactor_quotient a q t N ha hq ht hW hF hE hB

/-- Fully normalized fixed-radius Watson transformation.  After the central
prefactor identity replaces the square-root-free central coefficient, the
nonzero common multiplier `WatsonPrefactor * central4` is cancelled once.
The result places `finiteBaileyPrefactorCore` beside the right deformation
sum, which is the orientation required before sending the radius to infinity. -/
theorem finiteWatsonDeformationNormalized
    (a q t : ℂ) (N : ℕ)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N))
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteBaileyPrefactorCore a q t N *
        finiteRightDeformationSum a q t N =
      finiteLeftDeformationSum a q t N := by
  rcases hreg.toCenteredCauchyQuotientRegular.scalars with ⟨ha, hq, ht⟩
  have hF := hreg.toCenteredCauchyQuotientRegular.fourRawDen N (by omega)
  have hE := hreg.toCenteredCauchyQuotientRegular.eightRawDen N (by omega)
  have hW := finiteCauchyWatsonPrefactorDen_ne_zero_of_watson
    a q t N hwatson
  have hB := finiteBaileyPrefactorCoreDen_ne_zero_of_watson
    a q t N ha hq ht hwatson
  have hcentral := finiteCentralMultiplier_ne_zero a q t N hwatson
    hreg.toCenteredCauchyQuotientRegular
  have hpref := finiteCentralPrefactor_identity
    a q t N ha hq ht hW hF hE hB
  have hfinite := finiteWatsonDeformationIdentity a q t N hwatson hreg
  dsimp only at hcentral hpref hfinite
  apply mul_left_cancel₀ hcentral
  calc
    (watsonStandardPrefactor
          (a ^ 2 * (q ^ 2)⁻¹ ^ (2 * N)) (q ^ 2)
          ((1 / t) * (q ^ 2)⁻¹ ^ N) ((-a * q) * (q ^ 2)⁻¹ ^ N)
          (2 * N) * entryCauchyFourSourceTerm a q t N N) *
        (finiteBaileyPrefactorCore a q t N *
          finiteRightDeformationSum a q t N) =
      entryCauchyEightSourceTerm a q t N N *
        finiteRightDeformationSum a q t N := by rw [← hpref]; ring
    _ = watsonStandardPrefactor
          (a ^ 2 * (q ^ 2)⁻¹ ^ (2 * N)) (q ^ 2)
          ((1 / t) * (q ^ 2)⁻¹ ^ N) ((-a * q) * (q ^ 2)⁻¹ ^ N)
          (2 * N) *
        (entryCauchyFourSourceTerm a q t N N *
          finiteLeftDeformationSum a q t N) := hfinite
    _ = (watsonStandardPrefactor
          (a ^ 2 * (q ^ 2)⁻¹ ^ (2 * N)) (q ^ 2)
          ((1 / t) * (q ^ 2)⁻¹ ^ N) ((-a * q) * (q ^ 2)⁻¹ ^ N)
          (2 * N) * entryCauchyFourSourceTerm a q t N N) *
        finiteLeftDeformationSum a q t N := by ring

end RNotes.PartII.Chapter03.Entry_3_4_1


