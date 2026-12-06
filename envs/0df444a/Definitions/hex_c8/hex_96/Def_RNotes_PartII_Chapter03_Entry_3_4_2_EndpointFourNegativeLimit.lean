-- Prove2me | Definitions.hex_c8.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFourNegativeLimit
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFourNegativeLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:36:26.223906+00:00
-- url     : https://prove2.me/theorems/c8969ecd-e8ac-580e-a553-8e223351a5ad
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_EndpointFourNegativeLimit
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_EndpointFourNegativeLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_EndpointFourNegativeLimit of the rnote repository at 10f18208.

import Definitions.hex_af.hex_ae.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFourLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: fixed-index limit of the negative transformed endpoint

For a strict-negative centered index at distance `d`, the correction is the
removed denominator tail divided by the removed numerator tail.  We evaluate
it along radii `N+d`; this eliminates every natural-number subtraction while
keeping the same cofinal radius sequence.

The reciprocal numerator starts at `Q^-(N+2d)`.  Its compensating scale is
extracted from

```text
  Q^(N+d+2) = Q^(N+2d) * (Q^2 * Q^-d),
```

so the reciprocal product and `Q^(N+2d*d)` again become the polynomial
deformation.  The residual base `Q^2*Q^-d` is static and records the exact
negative-index exponent without encoding a truncated natural subtraction.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open Chapter02.LimitingSearsThomae

/-! ## Scaled geometric deformation -/

/-- A fixed inverse-parameter deformation is continuous along every scaled
geometric orbit `c Q^N`.  This public form extends the unscaled Chapter 2
limit and is needed because the negative Cauchy distance contributes the
constant scale `Q^(2d)`.
-/
theorem tendsto_inverseParameterDeformation_const_mul_qpow
    (Q c : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => inverseParameterDeformation Q (c * Q ^ N) n)
      atTop (𝓝 (inverseParameterDeformation Q 0 n)) := by
  have hpow : Tendsto (fun N : ℕ => c * Q ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ) :
      Tendsto (fun N : ℕ => c * Q ^ N) atTop (𝓝 (c * 0)))
  have hcontinuous :
      Tendsto (fun t : ℂ => inverseParameterDeformation Q t n)
        (𝓝 0) (𝓝 (inverseParameterDeformation Q 0 n)) := by
    unfold inverseParameterDeformation
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    exact tendsto_id.sub tendsto_const_nhds
  exact hcontinuous.comp hpow

/-! ## Exact negative numerator homogenization -/

/-- The removed negative numerator after combining its reciprocal product
with the matching geometric power.  The first factor is polynomial in the
moving parameter; all possible negative exponents are confined to the
static base `Q² Q^-d`.
-/
noncomputable def entryEndpointFourNegativeDeformedTailNum
    (a q : ℂ) (N d : ℕ) : ℂ :=
  let Q := q ^ 2
  inverseParameterDeformation Q (Q ^ (2 * d) * Q ^ N) d *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch (q * Q ^ N) Q d *
    (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d

/-- At radius `N+d`, the literal removed numerator equals its polynomially
homogenized form.  The proof is division-free with respect to all finite
q-Pochhammer factors; `q != 0` is used only to cancel powers of `Q` in the
geometric scale identity.
-/
theorem entryEndpointFourNegativeTailNum_add_eq_deformed
    (a q : ℂ) (N d : ℕ) (hq : q ≠ 0) :
    entryEndpointFourNegativeTailNum a q (N + d) d =
      entryEndpointFourNegativeDeformedTailNum a q N d := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have ht : Q ^ (2 * d) * Q ^ N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hQ)
  have htPower : Q ^ (2 * d) * Q ^ N = Q ^ (N + 2 * d) := by
    rw [← pow_add]
    congr 1
    omega
  have hdeform := finitePoch_inv_mul_pow_eq_deformation
    Q (Q ^ (2 * d) * Q ^ N) ht d
  have hinv : 1 / (Q ^ (2 * d) * Q ^ N) = Q⁻¹ ^ (N + 2 * d) := by
    rw [htPower, one_div, inv_pow]
  rw [hinv] at hdeform
  have hcancel : Q ^ d * Q⁻¹ ^ d = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hQ, one_pow]
  have htPower' :
      Q ^ (2 * d) * Q ^ N = Q ^ (N + d) * Q ^ d := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hscaleBase :
      Q ^ (N + d + 2) =
        (Q ^ (2 * d) * Q ^ N) * (Q ^ 2 * Q⁻¹ ^ d) := by
    rw [show Q ^ (N + d + 2) = Q ^ (N + d) * Q ^ 2 by rw [pow_add]]
    rw [htPower']
    calc
      Q ^ (N + d) * Q ^ 2 =
          Q ^ (N + d) * Q ^ 2 * (Q ^ d * Q⁻¹ ^ d) := by
        rw [hcancel, mul_one]
      _ = (Q ^ (N + d) * Q ^ d) * (Q ^ 2 * Q⁻¹ ^ d) := by ring
  have hmonomial :
      (-a / q * Q ^ (N + d + 2)) ^ d =
        (Q ^ (2 * d) * Q ^ N) ^ d *
          (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d := by
    rw [hscaleBase, mul_pow, mul_pow]
    ring
  unfold entryEndpointFourNegativeTailNum
    entryEndpointFourNegativeDeformedTailNum
  dsimp only
  rw [show (N + d) + d = N + 2 * d by omega,
    show (N + d) - d = N by omega, hmonomial]
  calc
    Upstream.finiteQPoch (Q⁻¹ ^ (N + 2 * d)) Q d *
          Upstream.finiteQPoch (-a * q * Q⁻¹ ^ d) Q d *
          Upstream.finiteQPoch (q * Q ^ N) Q d *
          ((Q ^ (2 * d) * Q ^ N) ^ d *
            (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d) =
        (Upstream.finiteQPoch (Q⁻¹ ^ (N + 2 * d)) Q d *
          (Q ^ (2 * d) * Q ^ N) ^ d) *
          Upstream.finiteQPoch (-a * q * Q⁻¹ ^ d) Q d *
          Upstream.finiteQPoch (q * Q ^ N) Q d *
          (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d := by ring
    _ = inverseParameterDeformation Q (Q ^ (2 * d) * Q ^ N) d *
          Upstream.finiteQPoch (-a * q * Q⁻¹ ^ d) Q d *
          Upstream.finiteQPoch (q * Q ^ N) Q d *
          (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d := by rw [hdeform]

/-! ## Fixed-distance endpoint -/

/-- The strict-negative correction after the radius has gone to infinity.
The orientation is the one forced by the backward split: the two static
removed denominator products divide the signed-triangular numerator
endpoint.  This definition deliberately retains the negative-shift products
for the subsequent source-index reversal theorem.
-/
noncomputable def entryEndpointFourNegativeLimitTerm
    (a q : ℂ) (d : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d *
      Upstream.finiteQPoch ((a * q * Q) * Q⁻¹ ^ d) Q d) /
    (((-1 : ℂ) ^ d * Q ^ Nat.choose d 2) *
      Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d *
      (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d)

/-- For fixed strict-negative distance `d`, the transformed correction along
the cofinal radii `N+d` converges to the explicit reversed-tail quotient.
Only the limiting numerator tail must be nonzero; the removed denominator
tail occurs in the numerator of the correction and may vanish harmlessly.
-/
theorem tendsto_entryEndpointFourNegativeCorrection_add
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (d : ℕ)
    (hstatic :
      Upstream.finiteQPoch
        ((-a * q) * (q ^ 2)⁻¹ ^ d) (q ^ 2) d ≠ 0) :
    Tendsto (fun N : ℕ =>
        entryEndpointFourNegativeCorrection a q (N + d) d)
      atTop (𝓝 (entryEndpointFourNegativeLimitTerm a q d)) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hdeform :=
    tendsto_inverseParameterDeformation_const_mul_qpow Q (Q ^ (2 * d)) hQ d
  have hqtail := tendsto_finiteQPoch_parameter_qpow q Q hQ d
  have hQtail := tendsto_finiteQPoch_parameter_qpow Q Q hQ d
  have hnum : Tendsto
      (fun N : ℕ => entryEndpointFourNegativeDeformedTailNum a q N d)
      atTop
      (𝓝 (inverseParameterDeformation Q 0 d *
        Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d * 1 *
        (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d)) := by
    simpa [entryEndpointFourNegativeDeformedTailNum, Q] using
      (((hdeform.mul_const
        (Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d)).mul
          hqtail).mul_const ((-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d))
  have hden : Tendsto
      (fun N : ℕ => entryEndpointFourNegativeTailDen a q (N + d) d)
      atTop
      (𝓝 (1 * Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d *
        Upstream.finiteQPoch ((a * q * Q) * Q⁻¹ ^ d) Q d)) := by
    simpa [entryEndpointFourNegativeTailDen, Q, pow_succ'] using
      ((hQtail.mul_const
        (Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d)).mul_const
          (Upstream.finiteQPoch ((a * q * Q) * Q⁻¹ ^ d) Q d))
  have hscalar : (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d ≠ 0 := by
    exact pow_ne_zero d (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ha) hq)
      (mul_ne_zero (pow_ne_zero _ hQ0) (pow_ne_zero _ (inv_ne_zero hQ0))))
  have hnumLimit :
      inverseParameterDeformation Q 0 d *
          Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d * 1 *
          (-a / q * (Q ^ 2 * Q⁻¹ ^ d)) ^ d ≠ 0 := by
    have hdeform0 : inverseParameterDeformation Q 0 d ≠ 0 := by
      rw [inverseParameterDeformation_at_zero]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hQ0)
    have hstatic' :
        Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d ≠ 0 := by
      simpa [Q] using hstatic
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hdeform0 hstatic') one_ne_zero) hscalar
  have ht := hden.div hnum hnumLimit
  have hevent :
      (fun N : ℕ => entryEndpointFourNegativeCorrection a q (N + d) d) =ᶠ[atTop]
        (fun N : ℕ =>
          entryEndpointFourNegativeTailDen a q (N + d) d /
            entryEndpointFourNegativeDeformedTailNum a q N d) := by
    filter_upwards with N
    unfold entryEndpointFourNegativeCorrection
    rw [entryEndpointFourNegativeTailNum_add_eq_deformed a q N d hq]
  have ht' := ht.congr' hevent.symm
  simpa [entryEndpointFourNegativeLimitTerm,
    inverseParameterDeformation_at_zero, Q] using ht'

/-- The two-sided Watson product package supplies the static centered
`(-aq)Q^-d` block required by the strict-negative quotient limit.  Thus the
source-facing form of the limit carries only the already established global
product regularity, not a new finite-product hypothesis at every distance.
-/
theorem tendsto_entryEndpointFourNegativeCorrection_add_of_products
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (d : ℕ) :
    Tendsto (fun N : ℕ =>
        entryEndpointFourNegativeCorrection a q (N + d) d)
      atTop (𝓝 (entryEndpointFourNegativeLimitTerm a q d)) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hstatic := Entry_3_4_1.finiteQPoch_centered_ne_zero
    (-a * q) Q hQ0 hQ hprod.negAq_forward (by
      convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp [Q]
      field_simp [ha, hq]) d d
  exact tendsto_entryEndpointFourNegativeCorrection_add
    a q ha hq hqn d (by simpa [Q] using hstatic)

/-! ## Reversal to the source negative index -/

/-- At distance `d=m+1`, the two static numerator products recombine into
the odd base-`q` product of the source negative bilateral coefficient.  The
extra final factor is `1-aq`; it is exactly the factor cancelled by the
central scalar.  The argument is a finite even/odd split followed by one
successor factor in each base-`q²` product.
-/
theorem entryEndpointFourNegative_static_products_eq_source
    (a q : ℂ) (m : ℕ) (hq : q ≠ 0) :
    Upstream.finiteQPoch
          ((a * (q ^ 2)) * (q ^ 2)⁻¹ ^ (m + 1)) (q ^ 2) (m + 1) *
        Upstream.finiteQPoch
          ((a * q * (q ^ 2)) * (q ^ 2)⁻¹ ^ (m + 1))
            (q ^ 2) (m + 1) =
      Upstream.finiteQPoch
          ((a * q) * q⁻¹ ^ (2 * m + 1)) q (2 * m + 1) *
        (1 - a * q) := by
  let Q : ℂ := q ^ 2
  let x : ℂ := (a * q) * q⁻¹ ^ (2 * m + 1)
  let B : ℂ := (a * Q) * Q⁻¹ ^ (m + 1)
  let C : ℂ := (a * q * Q) * Q⁻¹ ^ (m + 1)
  change Upstream.finiteQPoch B Q (m + 1) *
      Upstream.finiteQPoch C Q (m + 1) =
    Upstream.finiteQPoch x q (2 * m + 1) * (1 - a * q)
  have hQinv : Q⁻¹ = q⁻¹ ^ 2 := by
    dsimp [Q]
    rw [inv_pow]
  have hxB : x = B := by
    dsimp [x, B, Q]
    group
    calc
      a * q * q ^ (-1 - (m : ℤ) * 2) =
          a * (q ^ (1 : ℤ) * q ^ (-1 - (m : ℤ) * 2)) := by
        rw [zpow_one]
        ring
      _ = a * q ^ ((1 : ℤ) + (-1 - (m : ℤ) * 2)) := by
        rw [zpow_add₀ hq]
      _ = a * q ^ ((2 : ℤ) + (-2 - (m : ℤ) * 2)) := by
        congr 2
        ring
      _ = a * q ^ 2 * q ^ (-2 - (m : ℤ) * 2) := by
        rw [zpow_add₀ hq]
        group
  have hxC : x * q = C := by
    rw [hxB]
    dsimp [B, C]
    ring
  have hBend : B * Q ^ m = a := by
    have hmcancel : Q⁻¹ ^ m * Q ^ m = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m (pow_ne_zero 2 hq))]
    dsimp [B]
    rw [pow_succ]
    calc
      a * Q * (Q⁻¹ ^ m * Q⁻¹) * Q ^ m =
          a * (Q * Q⁻¹) * (Q⁻¹ ^ m * Q ^ m) := by ring
      _ = a := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hq), hmcancel]; ring
  have hCend : C * Q ^ m = a * q := by
    rw [← hxC, hxB]
    calc
      B * q * Q ^ m = (B * Q ^ m) * q := by ring
      _ = a * q := by rw [hBend]
  have hodd := Chapter01.Entry_1_7_2.finiteQPoch_odd x q m
  have hBsucc := Upstream.finiteQPoch_succ B Q m
  have hCsucc := Upstream.finiteQPoch_succ C Q m
  rw [hxC] at hodd
  rw [hxB] at hodd
  rw [hBend] at hodd hBsucc
  rw [hCend] at hCsucc
  have hodd' : Upstream.finiteQPoch B q (2 * m + 1) =
      Upstream.finiteQPoch B Q m * Upstream.finiteQPoch C Q m *
        (1 - a) := by
    simpa [Q] using hodd
  rw [hBsucc, hCsucc]
  calc
    Upstream.finiteQPoch B Q m * (1 - a) *
          (Upstream.finiteQPoch C Q m * (1 - a * q)) =
        (Upstream.finiteQPoch B Q m *
          Upstream.finiteQPoch C Q m * (1 - a)) *
            (1 - a * q) := by ring
    _ = Upstream.finiteQPoch B q (2 * m + 1) * (1 - a * q) := by
      rw [← hodd']
    _ = Upstream.finiteQPoch x q (2 * m + 1) * (1 - a * q) := by
      rw [hxB]

/-! ## The central scalar bridge -/

/-- The scalar identity connecting the endpoint sign/monomial to the bilateral
source scalar.  After expanding the base `(-a/q)(Q²Q⁻¹^{m+1})`, cancelling the
double parity sign, and collapsing q-power exponents modulo the triangular
number, the identity reduces to `a*q = a^{m+2} * q^{1-m²} * a^{-m} * q^{m²}`.
This is the negative companion of `entryEndpointFourPositive_scalar_eq_sourceWeight`.
-/
theorem entryEndpointFourNegative_scalar_eq_sourceWeight
    (a q : ℂ) (m : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    ((-1 : ℂ) ^ (m + 1) * (q ^ 2) ^ Nat.choose (m + 1) 2 *
          (-a / q * ((q ^ 2) ^ 2 * (q ^ 2)⁻¹ ^ (m + 1))) ^ (m + 1)) *
        ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)) =
      a * q := by
  rw [Nat.choose_two_right, Nat.succ_sub_one]
  rw [show (q ^ 2) ^ ((m + 1) * m / 2) = q ^ ((m + 1) * m) by
    rw [← pow_mul]; congr 1
    exact Nat.mul_div_cancel'
      (show 2 ∣ (m + 1) * m by rw [mul_comm]; exact Nat.two_dvd_mul_add_one m)]
  simp only [inv_pow]
  field_simp [ha, hq]
  group
  rw [show (1 + (↑m : ℤ)) = (↑(1 + m) : ℤ) by push_cast; ring]
  simp only [zpow_natCast]
  rw [neg_pow (a * q ^ 3 * q ^ (-2 - (↑m : ℤ) * 2)) (1 + m)]
  have hsign : (-1 : ℂ) ^ (1 + m) * (-1 : ℂ) ^ (1 + m) = 1 := by
    rw [← pow_add, show (1 + m) + (1 + m) = 2 * (1 + m) from by omega,
      pow_mul]; simp
  calc
    (-1 : ℂ) ^ (1 + m) * q ^ ((↑m : ℤ) + ↑m ^ 2) *
          ((-1 : ℂ) ^ (1 + m) *
            (a * q ^ 3 * q ^ ((-2 : ℤ) - ↑m * 2)) ^ (1 + m)) *
          q ^ (m ^ 2) =
        ((-1 : ℂ) ^ (1 + m) * (-1 : ℂ) ^ (1 + m)) *
          (q ^ ((↑m : ℤ) + ↑m ^ 2) *
            (a * q ^ 3 * q ^ ((-2 : ℤ) - ↑m * 2)) ^ (1 + m) *
            q ^ (m ^ 2)) := by ring
    _ = q ^ ((↑m : ℤ) + ↑m ^ 2) *
          (a * q ^ 3 * q ^ ((-2 : ℤ) - ↑m * 2)) ^ (1 + m) *
          q ^ (m ^ 2) := by rw [hsign, one_mul]
    _ = q * a ^ (1 + m) := by
        rw [mul_pow, mul_pow, ← pow_mul,
          show (q ^ ((-2 : ℤ) - ↑m * 2)) ^ (1 + m) =
            q ^ (((-2 : ℤ) - ↑m * 2) * ↑(1 + m)) from by
            rw [← zpow_natCast, ← zpow_mul],
          ← zpow_natCast q (3 * (1 + m)),
          ← zpow_natCast q (m ^ 2)]
        have hqe :
            q ^ ((↑m : ℤ) + ↑m ^ 2) *
              q ^ (↑(3 * (1 + m)) : ℤ) *
              q ^ (((-2 : ℤ) - ↑m * 2) * ↑(1 + m)) *
              q ^ (↑(m ^ 2) : ℤ) = q := by
          rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq,
            show (↑m : ℤ) + ↑m ^ 2 + ↑(3 * (1 + m)) +
              ((-2 - ↑m * 2) * ↑(1 + m)) + ↑(m ^ 2) = (1 : ℤ) from by
              push_cast; ring,
            zpow_one]
        calc
          q ^ ((↑m : ℤ) + ↑m ^ 2) *
                (a ^ (1 + m) * q ^ (↑(3 * (1 + m)) : ℤ) *
                  q ^ (((-2 : ℤ) - ↑m * 2) * ↑(1 + m))) *
                q ^ (↑(m ^ 2) : ℤ) =
            a ^ (1 + m) *
              (q ^ ((↑m : ℤ) + ↑m ^ 2) *
                q ^ (↑(3 * (1 + m)) : ℤ) *
                q ^ (((-2 : ℤ) - ↑m * 2) * ↑(1 + m)) *
                q ^ (↑(m ^ 2) : ℤ)) := by ring
          _ = a ^ (1 + m) * q := by rw [hqe]
          _ = q * a ^ (1 + m) := by ring

/-- Multiplication by the central scalar `a*q/(1-a*q)` turns the
strict-negative endpoint limit at distance `d = m+1` into the literal
negative bilateral term at index `m`.  Combined with the existing
`negativeBilateralTerm_eq_neg_secondTerm`, this gives the exact local bridge
needed before dominated convergence can pass from fixed indices to the
negative half-series.
-/
theorem entryEndpointFourNegativeLimitTerm_central_eq_neg_secondTerm
    (a q : ℂ) (m : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (haq : 1 - a * q ≠ 0) :
    (a * q / (1 - a * q)) *
        entryEndpointFourNegativeLimitTerm a q (m + 1) =
      -secondTerm a q m := by
  have hscalar := entryEndpointFourNegative_scalar_eq_sourceWeight a q m ha hq
  let Q : ℂ := q ^ 2
  let P := Upstream.finiteQPoch ((a * q) * q⁻¹ ^ (2 * m + 1)) q (2 * m + 1)
  let R := Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ (m + 1)) Q (m + 1)
  let S := ((-1 : ℂ) ^ (m + 1) * Q ^ Nat.choose (m + 1) 2) *
    (-a / q * (Q ^ 2 * Q⁻¹ ^ (m + 1))) ^ (m + 1)
  have hlimit : entryEndpointFourNegativeLimitTerm a q (m + 1) =
      (P * (1 - a * q)) / (S * R) := by
    unfold entryEndpointFourNegativeLimitTerm
    dsimp only [P, R, S, Q]
    rw [entryEndpointFourNegative_static_products_eq_source a q m hq]; ring
  have hsource : -secondTerm a q m =
      P / R * ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)) := by
    rw [← negativeBilateralTerm_eq_neg_secondTerm a q ha hq m]
    unfold negativeBilateralTerm; dsimp only [P, R, Q]; ring
  rw [hlimit, hsource]
  simp only [div_eq_mul_inv, mul_inv]
  have hcancel : (1 - a * q)⁻¹ * (1 - a * q) = 1 :=
    inv_mul_cancel₀ haq
  calc
    a * q * (1 - a * q)⁻¹ * (P * (1 - a * q) * (S⁻¹ * R⁻¹)) =
        (a * q) * ((1 - a * q)⁻¹ * (1 - a * q)) *
          P * S⁻¹ * R⁻¹ := by ring
    _ = (a * q) * 1 * P * S⁻¹ * R⁻¹ := by rw [hcancel]
    _ = P * R⁻¹ * ((a * q) * S⁻¹) := by ring
    _ = P * R⁻¹ * (S⁻¹ * (S * ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)))) := by
        rw [hscalar]; ring
    _ = P * R⁻¹ * ((S⁻¹ * S) * ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2))) := by
        ring
    _ = P * R⁻¹ * ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)) := by
        have hS : S ≠ 0 := by
          intro h
          have : (0 : ℂ) = a * q := by
            calc (0 : ℂ) = 0 * ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)) := by ring
              _ = S * ((a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)) := by rw [h]
              _ = a * q := hscalar
          exact mul_ne_zero ha hq this.symm
        rw [inv_mul_cancel₀ hS, one_mul]

/-- After the central scalar is restored, the strict-negative fixed-distance
endpoint converges directly to the negative of the second source summand.
This is the exact local bridge needed before a dominated-convergence argument
can pass from fixed distances to the negative half-series.
-/
theorem tendsto_entryEndpointFourNegativeCorrection_central
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) (m : ℕ) :
    Tendsto
      (fun N : ℕ =>
        (a * q / (1 - a * q)) *
          entryEndpointFourNegativeCorrection a q (N + (m + 1)) (m + 1))
      atTop (𝓝 (-secondTerm a q m)) := by
  have hconst : Tendsto
      (fun _ : ℕ => a * q / (1 - a * q)) atTop
      (𝓝 (a * q / (1 - a * q))) := tendsto_const_nhds
  have ht := hconst.mul
    (tendsto_entryEndpointFourNegativeCorrection_add_of_products
      a q ha hq hqn hprod (m + 1))
  simpa only [
    entryEndpointFourNegativeLimitTerm_central_eq_neg_secondTerm
      a q m ha hq haq] using ht

/-! ## Factorization through the generic Cauchy correction -/

/-- The negative correction factors as the limit term times a ratio of
N-dependent factors.  This ratio involves the same shifted-prefix products
as Entry 3.4.1, enabling transfer of uniform bounds.
-/
theorem entryEndpointFourNegativeCorrection_eq_mul_correction
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N) (hq : q ≠ 0) :
    entryEndpointFourNegativeCorrection a q (N + d) d =
      entryEndpointFourNegativeLimitTerm a q d *
        (Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) d *
          Chapter02.LimitingSearsThomae.inverseParameterDeformation
            (q ^ 2) 0 d /
          (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
            Chapter02.LimitingSearsThomae.inverseParameterDeformation
              (q ^ 2) ((q ^ 2) ^ (2 * d) * (q ^ 2) ^ N) d)) := by
  have hQ : (q ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hq
  unfold entryEndpointFourNegativeCorrection
  rw [entryEndpointFourNegativeTailNum_add_eq_deformed a q N d hq]
  unfold entryEndpointFourNegativeDeformedTailNum
    entryEndpointFourNegativeTailDen
    entryEndpointFourNegativeLimitTerm
  dsimp only
  rw [show (N + d) - d + 1 = N + 1 from by omega]
  have hsign : ((-1 : ℂ) ^ d * (q ^ 2) ^ Nat.choose d 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero _ hQ)
  simp only [Chapter02.LimitingSearsThomae.inverseParameterDeformation_at_zero]
  field_simp [hsign]

/-! ## Uniform bounds on the negative correction ratio -/

/-- The N-dependent ratio in the negative correction is uniformly bounded.
This uses the deformation factorization via `inverseParameterDeformation_
const_mul_qpow` to convert the deformation into a shifted-prefix product,
then applies three shifted-prefix bounds.
-/
theorem exists_negativeCorrection_ratio_norm_bound
    (q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N d : ℕ, d ≤ N →
      ‖Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) d *
          Chapter02.LimitingSearsThomae.inverseParameterDeformation
            (q ^ 2) 0 d /
        (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
          Chapter02.LimitingSearsThomae.inverseParameterDeformation
            (q ^ 2) ((q ^ 2) ^ (2 * d) * (q ^ 2) ^ N) d)‖ ≤ C := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]; rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    Chapter02.LimitingSearsThomae.exists_shiftedFinitePoch_norm_bound Q Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      q Q hQ (qPochhammerInfinity_ne_zero_of_norm_lt_one q Q hqn hQ)
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      Q Q hQ (eulerPochhammerInfinity_ne_zero Q hQ)
  refine ⟨C₁ * C₂ * C₃,
    mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0, ?_⟩
  intro N d hN
  have hsign : (-1 : ℂ) ^ d * Q ^ Nat.choose d 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero _ hQ0)
  rw [Chapter02.LimitingSearsThomae.inverseParameterDeformation_at_zero]
  rw [Entry_3_4_1.inverseParameterDeformation_const_mul_qpow
    Q (Q ^ (2 * d)) N d hN]
  have hshift : Q ^ (2 * d) * Q ^ (N + 1 - d) = Q * Q ^ (N + d) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [hshift, pow_succ' Q N]; dsimp only [Q]
  rw [show Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d *
      ((-1 : ℂ) ^ d * (q ^ 2) ^ Nat.choose d 2) /
    (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
      ((-1 : ℂ) ^ d * (q ^ 2) ^ Nat.choose d 2 *
        Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N + d)) (q ^ 2) d)) =
    Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d /
      Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
    (1 / Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N + d)) (q ^ 2) d) from by
    field_simp [hsign]]
  rw [norm_mul, norm_div, one_div, norm_inv]
  calc
    ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d‖ /
          ‖Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d‖ *
        ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N + d)) (q ^ 2) d‖⁻¹ =
      ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d‖ *
        ‖(Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d)⁻¹‖ *
        ‖(Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N + d)) (q ^ 2) d)⁻¹‖ := by
      rw [norm_inv, norm_inv]; ring
    _ ≤ C₁ * C₂ * C₃ :=
      mul_le_mul
        (mul_le_mul (hC₁ N d) (hC₂ N d) (norm_nonneg _) hC₁0)
        (hC₃ (N + d) d) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0)

/-! ## Dominated convergence for the negative half -/

/-- The negative radius term: the central-scalar-weighted endpoint correction
at fixed distance `m+1`, extended with zero outside `m+1 ≤ N`.
-/
noncomputable def negativeRadiusTerm (a q : ℂ) (N m : ℕ) : ℂ :=
  if m + 1 ≤ N then
    (a * q / (1 - a * q)) *
      entryEndpointFourNegativeCorrection a q (N + (m + 1)) (m + 1)
  else 0

/-- For each fixed `m`, the negative radius term converges to
`-secondTerm m`.
-/
theorem tendsto_negativeRadiusTerm
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) (m : ℕ) :
    Tendsto (fun N : ℕ => negativeRadiusTerm a q N m)
      atTop (nhds (-secondTerm a q m)) := by
  have ht := tendsto_entryEndpointFourNegativeCorrection_central
    a q ha hq hqn hprod haq m
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (m + 1)] with N hN
  simp [negativeRadiusTerm, hN]

/-- The negative dominated convergence: the sum of central-scalar-weighted
negative corrections converges to the negated second series.
-/
theorem tendsto_negativeRadiusSum
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.range N,
        (a * q / (1 - a * q)) *
          entryEndpointFourNegativeCorrection a q (N + (m + 1)) (m + 1))
      atTop (nhds (-secondSeries a q)) := by
  have hqn := hsource.1
  let Q : ℂ := q ^ 2
  let ratio (N : ℕ) (d : ℕ) : ℂ :=
    Upstream.finiteQPoch (Q ^ (N + 1)) Q d *
      Chapter02.LimitingSearsThomae.inverseParameterDeformation Q 0 d /
    (Upstream.finiteQPoch (q * Q ^ N) Q d *
      Chapter02.LimitingSearsThomae.inverseParameterDeformation
        Q (Q ^ (2 * d) * Q ^ N) d)
  obtain ⟨C, hC0, hC⟩ :=
    exists_negativeCorrection_ratio_norm_bound q hq hqn
  have hsecond := secondTerm_summable hsource hden
  have hbound : Summable (fun m : ℕ => C * ‖secondTerm a q m‖) :=
    hsecond.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      ‖negativeRadiusTerm a q N m‖ ≤ C * ‖secondTerm a q m‖ :=
    Eventually.of_forall fun N m => by
      by_cases hm : m + 1 ≤ N
      · rw [negativeRadiusTerm, if_pos hm,
          entryEndpointFourNegativeCorrection_eq_mul_correction
            a q N (m + 1) hm hq,
          show (a * q / (1 - a * q)) *
            (entryEndpointFourNegativeLimitTerm a q (m + 1) *
              ratio N (m + 1)) =
            -secondTerm a q m * ratio N (m + 1) from by
            rw [← entryEndpointFourNegativeLimitTerm_central_eq_neg_secondTerm
              a q m ha hq haq]; ring,
          norm_mul, norm_neg]
        calc
          ‖secondTerm a q m‖ * ‖ratio N (m + 1)‖ ≤
              ‖secondTerm a q m‖ * C :=
            mul_le_mul_of_nonneg_left (hC N (m + 1) hm) (norm_nonneg _)
          _ = C * ‖secondTerm a q m‖ := mul_comm _ _
      · rw [negativeRadiusTerm, if_neg hm, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_negativeRadiusTerm a q ha hq hqn hprod haq)
    hdominated
  have hfinite (N : ℕ) :
      (∑' m : ℕ, negativeRadiusTerm a q N m) =
        ∑ m ∈ Finset.range N,
          (a * q / (1 - a * q)) *
            entryEndpointFourNegativeCorrection
              a q (N + (m + 1)) (m + 1) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [negativeRadiusTerm, if_pos]
      exact Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    · intro m hm
      rw [negativeRadiusTerm, if_neg]
      simpa [Finset.mem_range] using hm
  rw [show -secondSeries a q = ∑' m : ℕ, -secondTerm a q m from by
    rw [secondSeries, tsum_neg]]
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-! ## Combined Cauchy sum convergence -/

/-- The complete Cauchy sum of central-scalar-weighted endpoint corrections
converges to the bilateral source difference `firstSeries - secondSeries`.
This combines the positive and negative dominated convergence results.
-/
theorem tendsto_endpointCauchySum
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1),
          (a * q / (1 - a * q)) *
            entryEndpointFourPositiveCorrection a q N n) +
        (∑ m ∈ Finset.range N,
          (a * q / (1 - a * q)) *
            entryEndpointFourNegativeCorrection a q (N + (m + 1)) (m + 1)))
      atTop (nhds (firstSeries a q - secondSeries a q)) := by
  rw [show firstSeries a q - secondSeries a q =
      firstSeries a q + (-secondSeries a q) from sub_eq_add_neg _ _]
  exact (tendsto_positiveRadiusSum hsource hq hden).add
    (tendsto_negativeRadiusSum ha hq hsource hden hprod haq)

end RNotes.PartII.Chapter03.Entry_3_4_2


