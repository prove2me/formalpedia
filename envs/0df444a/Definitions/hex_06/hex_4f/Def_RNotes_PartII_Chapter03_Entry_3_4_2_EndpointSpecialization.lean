-- Prove2me | Definitions.hex_06.hex_4f.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointSpecialization
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_EndpointSpecialization
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:06.245723+00:00
-- url     : https://prove2.me/theorems/064f4b0f-1d6d-5a29-a648-5aa9afd3b2d4
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_EndpointSpecialization
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_EndpointSpecialization` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_EndpointSpecialization of the rnote repository at 10f18208.

import Definitions.hex_27.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointTerms

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: specialization of the homogeneous endpoint

The homogeneous endpoint formulas still use Watson's five generic
parameters.  This file performs the exact Entry 3.4.2 substitution at base
`Q=q^2`.  The resulting expressions are deliberately not Cauchy-split yet:
they expose the shifted product families and the two radius-dependent
monomials that the positive and strict-negative reflections must normalize.

Keeping this specialization as a separate algebraic layer prevents two easy
sign errors.  The `8phi7` argument is `-a*Q^(N+2)`, whereas the reciprocal
lower parameter on the `4phi3` side is
`(q/a)*Q^(-(N+1))`; after the signed triangular factors are divided, the
`4phi3` monomial is therefore `(-a/q*Q^(N+2))^k`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-! ## Specialized endpoint coefficients -/

/-- The `8phi7` endpoint after substituting the Entry 3.4.2 parameters.

The numerator and denominator retain the identical `(b;Q)_k` factors.  They
are not cancelled here because later quotient theorems must state explicitly
the regular locus on which cancellation is legitimate.  The other lower
parameters are the one-step shifts of `aq Q^-N` and `-aq Q^-N`.
-/
noncomputable def entryEndpointEightPhiTerm
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
  let b := (a * Q) * Q⁻¹ ^ N
  let c := (a * q) * Q⁻¹ ^ N
  let e := (-a * q) * Q⁻¹ ^ N
  (1 - s * Q ^ (2 * k)) / (1 - s) *
    ((Upstream.finiteQPoch s Q k * Upstream.finiteQPoch b Q k *
        Upstream.finiteQPoch c Q k *
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) *
        Upstream.finiteQPoch e Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch b Q k *
        Upstream.finiteQPoch (c * Q) Q k *
        Upstream.finiteQPoch (e * Q) Q k *
        Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q k)) *
    (-a * Q ^ (N + 2)) ^ k

/-- The `4phi3` endpoint after the same substitution.

Its fourth upper parameter collapses to `q`.  The deformation denominator is
the power of `(q/a) Q^(-(N+1))`; retaining it beside the signed triangular
factor records exactly where the negative sign in the eventual Cauchy
monomial comes from.
-/
noncomputable def entryEndpointFourPhiTerm
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let b := (a * Q) * Q⁻¹ ^ N
  let c := (a * q) * Q⁻¹ ^ N
  let e := (-a * q) * Q⁻¹ ^ N
  (Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
      ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) *
      Upstream.finiteQPoch e Q k *
      Upstream.finiteQPoch q Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch b Q k *
      Upstream.finiteQPoch (c * Q) Q k *
      (((q / a) * Q⁻¹ ^ (N + 1)) ^ k * Q ^ Nat.choose k 2)) *
    Q ^ k

/-- The `4phi3` endpoint after cancelling only the nonzero triangular base
power.  This is the quotient form suited to a Cauchy split: all
radius-dependent scalar behavior is concentrated in the single monomial
`(-a/q*Q^(N+2))^k`, while the four upper and three lower finite products stay
visible.
-/
noncomputable def entryEndpointFourReducedTerm
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let b := (a * Q) * Q⁻¹ ^ N
  let c := (a * q) * Q⁻¹ ^ N
  let e := (-a * q) * Q⁻¹ ^ N
  (Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
      Upstream.finiteQPoch e Q k * Upstream.finiteQPoch q Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch b Q k *
      Upstream.finiteQPoch (c * Q) Q k) *
    (-a / q * Q ^ (N + 2)) ^ k

/-! ## Parameter arithmetic -/

/-- The five derived Watson parameters on the `8phi7` denominator and in its
series argument reduce to the shifted families displayed above.  Packaging
the arithmetic in one conjunction makes later source-fidelity audits inspect
the whole specialization at once.
-/
theorem endpointEight_parameter_specialization
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
    let b := (a * Q) * Q⁻¹ ^ N
    let c := (a * q) * Q⁻¹ ^ N
    let e := (-a * q) * Q⁻¹ ^ N
    s * Q / b = b ∧
      s * Q / c = c * Q ∧
      s * Q / e = e * Q ∧
      s * Q ^ (2 * N + 1) = a ^ 2 * Q ^ 2 ∧
      s ^ 2 * Q ^ (2 * N + 2) / (b * c * e) =
        -a * Q ^ (N + 2) := by
  dsimp only
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  constructor
  · field_simp [ha, hq, hQ]
    ring
  constructor
  · field_simp [ha, hq, hQ]
    ring
  constructor
  · field_simp [ha, hq, hQ]
    ring
  constructor
  · field_simp [ha, hq, hQ]
    have hlast :
        (q ^ 2)⁻¹ ^ (2 * N) * (q ^ 2) ^ (2 * N + 1) = q ^ 2 := by
      rw [show (q ^ 2) ^ (2 * N + 1) =
          (q ^ 2) ^ (2 * N) * (q ^ 2) by rw [pow_succ],
        ← mul_assoc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ), one_mul]
    simpa only [one_div] using hlast
  · field_simp [ha, hq, hQ]
    let Q : ℂ := q ^ 2
    have hQ' : Q ≠ 0 := hQ
    have hc (r : ℕ) : Q⁻¹ ^ r * Q ^ r = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero r hQ')]
    have hleft :
        (Q⁻¹ ^ (2 * N)) ^ 2 * Q ^ (2 * N + 2) =
          Q⁻¹ ^ (2 * N) * Q ^ 2 := by
      rw [← pow_mul, show 2 * N * 2 = 2 * N + 2 * N by omega,
        pow_add, pow_add]
      calc
        (Q⁻¹ ^ (2 * N) * Q⁻¹ ^ (2 * N)) *
              (Q ^ (2 * N) * Q ^ 2) =
            (Q⁻¹ ^ (2 * N) * Q ^ (2 * N)) *
              (Q⁻¹ ^ (2 * N) * Q ^ 2) := by ring
        _ = Q⁻¹ ^ (2 * N) * Q ^ 2 := by rw [hc, one_mul]
    have hright :
        (Q⁻¹ ^ N) ^ 3 * Q ^ (N + 2) =
          Q⁻¹ ^ (2 * N) * Q ^ 2 := by
      rw [← pow_mul, show N * 3 = 2 * N + N by omega,
        pow_add, pow_add]
      calc
        (Q⁻¹ ^ (2 * N) * Q⁻¹ ^ N) * (Q ^ N * Q ^ 2) =
            Q⁻¹ ^ (2 * N) * (Q⁻¹ ^ N * Q ^ N) * Q ^ 2 := by ring
        _ = Q⁻¹ ^ (2 * N) * Q ^ 2 := by rw [hc, mul_one]
    have heq :
        (Q⁻¹ ^ (2 * N)) ^ 2 * Q ^ (2 * N + 2) =
          (Q⁻¹ ^ N) ^ 3 * Q ^ (N + 2) := hleft.trans hright.symm
    simpa only [Q, one_div] using congrArg Neg.neg heq

/-- The two derived `4phi3` parameters are `q` and
`(q/a)Q^(-(N+1))`.  The latter is stated after the outer minus sign in the
homogeneous denominator has been applied, so no sign is hidden downstream.
-/
theorem endpointFour_parameter_specialization
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
    let b := (a * Q) * Q⁻¹ ^ N
    let c := (a * q) * Q⁻¹ ^ N
    let e := (-a * q) * Q⁻¹ ^ N
    s * Q / (b * c) = q ∧
      -(e * Q⁻¹ ^ (2 * N) / s) =
        (q / a) * Q⁻¹ ^ (N + 1) := by
  dsimp only
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  constructor
  · field_simp [ha, hq, hQ]
    ring
  · field_simp [ha, hq, hQ]
    let Q : ℂ := q ^ 2
    have hQ' : Q ≠ 0 := hQ
    have hshift : Q⁻¹ ^ N = Q * Q⁻¹ ^ (N + 1) := by
      rw [pow_succ]
      calc
        Q⁻¹ ^ N = 1 * Q⁻¹ ^ N := by ring
        _ = (Q * Q⁻¹) * Q⁻¹ ^ N := by rw [mul_inv_cancel₀ hQ']
        _ = Q * (Q⁻¹ ^ N * Q⁻¹) := by ring
    simpa only [one_div] using hshift

/-! ## Scalar normalization of the transformed endpoint -/

/-- A common nonzero triangular base power cancels from the homogeneous
deformation quotient.  The lemma is intentionally generic in the scale `C`:
it records the exact algebra used by the transformed endpoint without
assuming that any passive product denominator is nonzero.
-/
theorem signedTriangularScale_cancel
    (Q C Z : ℂ) (k r : ℕ) (hQ : Q ≠ 0) (hZ : -Q / C = Z) :
    (((-1 : ℂ) ^ k * Q ^ r) / (C ^ k * Q ^ r)) * Q ^ k = Z ^ k := by
  rw [div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow,
    show ((-1 : ℂ) ^ k * Q ^ r) * (C⁻¹ ^ k * Q⁻¹ ^ r) * Q ^ k =
      ((-1 : ℂ) * Q * C⁻¹) ^ k * (Q ^ r * Q⁻¹ ^ r) by
        rw [mul_pow]
        ring,
    ← mul_pow, mul_inv_cancel₀ hQ, one_pow, mul_one]
  rw [show (-1 : ℂ) * Q * C⁻¹ = -Q / C by rw [div_eq_mul_inv]; ring, hZ]

/-- The reciprocal scale of the specialized `4phi3` coefficient produces
the monomial `-a/q*Q^(N+2)` after multiplication by the series base `Q`.
This is the radius exponent used in both centered halves.
-/
theorem endpointFour_scale_base
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    (-Q / ((q / a) * Q⁻¹ ^ (N + 1)) =
      -a / q * Q ^ (N + 2)) := by
  dsimp only
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  apply (div_eq_iff (mul_ne_zero (div_ne_zero hq ha)
    (pow_ne_zero _ (inv_ne_zero hQ)))).2
  rw [show (q ^ 2) ^ (N + 2) =
      (q ^ 2) ^ (N + 1) * (q ^ 2) by
        rw [show N + 2 = (N + 1) + 1 by omega, pow_add, pow_one]]
  field_simp [ha, hq]
  have hc :
      (q ^ 2) ^ (N + 1) * (q ^ 2)⁻¹ ^ (N + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hQ, one_pow]
  rw [show (q ^ 2) ^ (N + 1) * (1 / q ^ 2) ^ (N + 1) = 1 by
    simpa only [one_div] using hc]

/-- The explicit `4phi3` endpoint equals its reduced Cauchy quotient on the
nonzero source-parameter locus.  Only the triangular power and its scale are
cancelled; the finite q-Pochhammer denominator is left untouched, including
at its possible zeros.
-/
theorem entryEndpointFourPhiTerm_eq_reduced
    (a q : ℂ) (N k : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    entryEndpointFourPhiTerm a q N k =
      entryEndpointFourReducedTerm a q N k := by
  let Q : ℂ := q ^ 2
  let X : ℂ :=
    Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
      Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch q Q k
  let D : ℂ :=
    Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch (((a * q) * Q⁻¹ ^ N) * Q) Q k
  let C : ℂ := (q / a) * Q⁻¹ ^ (N + 1)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hscale :
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          (C ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        (-a / q * Q ^ (N + 2)) ^ k := by
    apply signedTriangularScale_cancel Q C _ k (Nat.choose k 2) hQ
    simpa only [Q, C] using endpointFour_scale_base a q N ha hq
  unfold entryEndpointFourPhiTerm entryEndpointFourReducedTerm
  dsimp only
  rw [show
      Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ (2 * N)) (q ^ 2) k *
            ((-1 : ℂ) ^ k * (q ^ 2) ^ Nat.choose k 2) *
            Upstream.finiteQPoch ((-a * q) * (q ^ 2)⁻¹ ^ N) (q ^ 2) k *
            Upstream.finiteQPoch q (q ^ 2) k =
          X * ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) by
        dsimp [X, Q]
        ring]
  change (X * ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2)) /
      (D * (C ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
    X / D * (-a / q * Q ^ (N + 2)) ^ k
  calc
    (X * ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2)) /
          (D * (C ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        (X / D) *
          ((((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
            (C ^ k * Q ^ Nat.choose k 2)) * Q ^ k) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = X / D * (-a / q * Q ^ (N + 2)) ^ k := by rw [hscale]

/-! ## Exact bridges from generic Watson notation -/

/-- The generic `8phi7` endpoint is exactly the specialized coefficient.
Only field arithmetic uses `a≠0` and `q≠0`; no finite product is
cancelled, so the statement remains valid independently of endpoint product
regularity.
-/
theorem watsonEndpointEightPhiTerm_entry_specialization
    (a q : ℂ) (N k : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
    watsonEndpointEightPhiTerm s Q
        ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
        ((-a * q) * Q⁻¹ ^ N) (2 * N) k =
      entryEndpointEightPhiTerm a q N k := by
  dsimp only
  obtain ⟨hb, hc, he, hlast, harg⟩ :=
    endpointEight_parameter_specialization a q N ha hq
  unfold watsonEndpointEightPhiTerm entryEndpointEightPhiTerm
  dsimp only
  rw [hb, hc, he, hlast, harg]

/-- The analogous exact bridge for the `4phi3` endpoint.  In particular, it
certifies the reciprocal scale constant before any triangular power is
cancelled.
-/
theorem watsonEndpointFourPhiTerm_entry_specialization
    (a q : ℂ) (N k : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
    watsonEndpointFourPhiTerm s Q
        ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
        ((-a * q) * Q⁻¹ ^ N) (2 * N) k =
      entryEndpointFourPhiTerm a q N k := by
  dsimp only
  obtain ⟨hupper, hlower⟩ :=
    endpointFour_parameter_specialization a q N ha hq
  have hbase :
      ((a ^ 2 * (q ^ 2)) * (q ^ 2)⁻¹ ^ (2 * N)) * (q ^ 2) /
          ((a * (q ^ 2)) * (q ^ 2)⁻¹ ^ N) =
        (a * (q ^ 2)) * (q ^ 2)⁻¹ ^ N := by
    exact (endpointEight_parameter_specialization a q N ha hq).1
  have hcshift :
      ((a ^ 2 * (q ^ 2)) * (q ^ 2)⁻¹ ^ (2 * N)) * (q ^ 2) /
          ((a * q) * (q ^ 2)⁻¹ ^ N) =
        ((a * q) * (q ^ 2)⁻¹ ^ N) * (q ^ 2) := by
    exact (endpointEight_parameter_specialization a q N ha hq).2.1
  unfold watsonEndpointFourPhiTerm entryEndpointFourPhiTerm
  dsimp only
  rw [hupper, hbase, hcshift, hlower]

/-- In centered integer coordinates, evaluation at the homogeneous endpoint
followed by the exact parameter specialization yields the explicit
`8phi7` coefficient with natural index `toNat (N+j)`.
-/
theorem centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
    (a q : ℂ) (N : ℕ) (j : ℤ) (ha : a ≠ 0) (hq : q ≠ 0) :
    centeredHomogeneousEightPhiTerm a q 0 N j =
      entryEndpointEightPhiTerm a q N (Int.toNat ((N : ℤ) + j)) := by
  rw [centeredHomogeneousEightPhiTerm_at_zero]
  exact watsonEndpointEightPhiTerm_entry_specialization a q N _ ha hq

/-- The matching centered bridge for the `4phi3` coefficient. -/
theorem centeredHomogeneousFourPhiTerm_zero_eq_entryEndpoint
    (a q : ℂ) (N : ℕ) (j : ℤ) (ha : a ≠ 0) (hq : q ≠ 0) :
    centeredHomogeneousFourPhiTerm a q 0 N j =
      entryEndpointFourPhiTerm a q N (Int.toNat ((N : ℤ) + j)) := by
  rw [centeredHomogeneousFourPhiTerm_at_zero]
  exact watsonEndpointFourPhiTerm_entry_specialization a q N _ ha hq

end RNotes.PartII.Chapter03.Entry_3_4_2


