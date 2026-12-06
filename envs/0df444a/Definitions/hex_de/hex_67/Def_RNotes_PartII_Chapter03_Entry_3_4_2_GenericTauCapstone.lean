-- Prove2me | Definitions.hex_de.hex_67.Def_RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauCapstone
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauCapstone
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:34:58.700671+00:00
-- url     : https://prove2.me/theorems/de6790e0-e232-56c9-be6f-510d2eede05f
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_GenericTauCapstone
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_GenericTauCapstone` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_GenericTauCapstone of the rnote repository at 10f18208.

import Definitions.hex_32.hex_a2.Def_RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorCore
import Definitions.hex_ee.hex_07.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusBounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: exploratory right-side deformation estimates

The Watson identity at Entry 3.4.2's centered parameters:
```text
  finiteHomogeneousEightPhiSum(τ, N) =
    centeredHomogeneousPrefactor(τ, N) × finiteHomogeneousFourPhiSum(τ, N)
```

is proved in `HomogeneousWatson.lean` (for each finite N and generic τ).

The capstone needs: bilateral = sourceNumerator / sourceProductDenominator.

The LEFT side (4φ₃ sum) → bilateral as N → ∞ (proved by endpoint DCT at τ=0,
extends to generic τ via the correction lemmas in GenericTauConvergence.lean).

The RIGHT side (prefactor × 4φ₃ sum) equals the LEFT side (Watson identity),
so it also → bilateral. But to extract the PRODUCT FORM, we need the
normalized right deformation terms (the centering).

This file records estimates for a candidate right-side deformation.  The
pointwise convergence, uniform bounds, summability, and Tannery theorems are
valid for the definitions below.  An exact-coefficient audit subsequently
showed that these definitions are not the normalized Entry 3.4.2 Watson
terms: their endpoint halves do not assemble into
`f(q⁶/a³, a³)`, and the candidate prefactor misses a transport factor.
They therefore cannot be used directly in the capstone.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open Chapter02.LimitingSearsThomae

/-! ## Current frontier

The following pieces are in place:

1. **Bilateral reassembly**: `baileyBilateralSeries_eq_sourceSeries` (in Entry_3_4_2.lean)
   bilateral = firstSeries - secondSeries

2. **Endpoint DCT**: positive and negative corrections proved convergent
   (EndpointFourLimit.lean, EndpointFourNegativeLimit.lean)

3. **Generic-τ convergence**: 9 lemmas in GenericTauConvergence.lean
   - Pointwise convergence of deformation polynomials
   - Quadratic decay of left corrections
   - Ratio convergence to 1
   - Endpoint nonvanishing

4. **Exploratory prefactor core**: its endpoint evaluation and convergence
   are proved, but it is not an exact Watson normalization

**What remains for the capstone**:
- derive the exact normalized right terms from the central Watson quotient,
  keeping fixed `t=-τ` separate from the raw coordinate `t*Q^N`;
- prove their convergence to the separately formalized product-side theta;
- derive the exact prefactor including the transport factor;
- assemble and identify the source product.
-/

/-! ## Right deformation terms for Entry 3.4.2

These parallel Entry 3.4.1's `rightNegativeDeformationTerm` but with
the shifted Bailey parameter `A₂ = a²Q` instead of `A = a²`. -/

/-- The positive term in the exploratory right deformation family.
Its endpoint is not the product-side theta summand of Entry 3.4.2. -/
noncomputable def rightDeformationTerm342
    (a q t : ℂ) (n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  Upstream.finiteQPoch (-a * Q) Q n *
      (-a ^ 3) ^ n *
      inverseParameterDeformation Q t n *
      Q ^ (n ^ 2) /
    (Upstream.finiteQPoch (-a) Q n *
      Upstream.finiteQPoch (A₂ * Q * t) Q n)

/-- At `t = 0`, the `inverseParameterDeformation` contributes
`(-1)^n Q^{n choose 2}` and the moving product `(A₂Qt;Q)_n` becomes 1. -/
theorem rightDeformationTerm342_at_zero (a q : ℂ) (n : ℕ) :
    rightDeformationTerm342 a q 0 n =
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n /
          Upstream.finiteQPoch (-a) (q ^ 2) n *
        (-a ^ 3) ^ n * (-1 : ℂ) ^ n *
        (q ^ 2) ^ Nat.choose n 2 * (q ^ 2) ^ (n ^ 2) := by
  unfold rightDeformationTerm342
  simp only [mul_zero, finiteQPoch_zero_eq_one,
    inverseParameterDeformation_at_zero, mul_one]
  ring

/-! ## Right Cauchy corrections for Entry 3.4.2

The right Cauchy correction is the ratio between the actual centered 8φ₇
term at radius N and the right deformation term. In Entry 3.4.1, these
corrections do NOT depend on t (the homogeneous coordinate). For
Entry 3.4.2 with the shifted Bailey parameter, the same structure holds:
the corrections involve only Q^N-based shifts, not the t-parameter. -/

/-- The positive-index Cauchy correction on the 8φ₇ side for Entry 3.4.2.
Parallels Entry 3.4.1's `cauchyRightPositiveCorrection` but with `A₂=a²Q`. -/
noncomputable def cauchyRightPositiveCorrection342
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  inverseParameterDeformation Q (Q ^ N / A₂) n *
      inverseParameterDeformation Q (Q ^ N) n /
    (Q ^ (2 * Nat.choose n 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (A₂ * Q ^ (N + 1)) Q n)

/-- At radius `N = 0`, the correction is `1`. -/
@[simp] theorem cauchyRightPositiveCorrection342_zero
    (a q : ℂ) :
    cauchyRightPositiveCorrection342 a q 0 0 = 1 := by
  simp [cauchyRightPositiveCorrection342, inverseParameterDeformation,
    Upstream.finiteQPoch]

/-- The negative-index Cauchy correction on the 8φ₇ side for Entry 3.4.2. -/
noncomputable def cauchyRightNegativeCorrection342
    (a q : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  inverseParameterDeformation Q (Q ^ N) m *
      inverseParameterDeformation Q (A₂ * Q ^ N) m /
    (Q ^ (2 * Nat.choose m 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      Upstream.finiteQPoch (Q ^ (N + 1) / A₂) Q m)

/-! ## Pointwise convergence of the right Cauchy corrections -/

private theorem cauchyRightPositiveCorrection342_eq (a q : ℂ) (N n : ℕ) :
    cauchyRightPositiveCorrection342 a q N n =
      inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N / (a ^ 2 * q ^ 2)) n *
          inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) n /
        ((q ^ 2) ^ (2 * Nat.choose n 2) *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
          Upstream.finiteQPoch (a ^ 2 * q ^ 2 * (q ^ 2) ^ (N + 1)) (q ^ 2) n) :=
  rfl

private theorem cauchyRightNegativeCorrection342_eq (a q : ℂ) (N m : ℕ) :
    cauchyRightNegativeCorrection342 a q N m =
      inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) m *
          inverseParameterDeformation (q ^ 2) (a ^ 2 * q ^ 2 * (q ^ 2) ^ N) m /
        ((q ^ 2) ^ (2 * Nat.choose m 2) *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) m *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1) / (a ^ 2 * q ^ 2)) (q ^ 2) m) :=
  rfl

open Filter Topology in
/-- At each fixed nonnegative index, the positive right Cauchy correction
for Entry 3.4.2 tends to one. -/
theorem tendsto_cauchyRightPositiveCorrection342_one
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => cauchyRightPositiveCorrection342 a q N n)
      atTop (𝓝 1) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hnum₁ := Entry_3_4_1.tendsto_inverseParameterDeformation_const_mul_qpow
    (q ^ 2) (1 / (a ^ 2 * q ^ 2)) hQ n
  have hnum₂ := Entry_3_4_1.tendsto_inverseParameterDeformation_const_mul_qpow
    (q ^ 2) 1 hQ n
  have hden₁ := tendsto_finiteQPoch_parameter_qpow (q ^ 2) (q ^ 2) hQ n
  have hden₂ := tendsto_finiteQPoch_parameter_qpow
    (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) hQ n
  have htri : (q ^ 2) ^ (2 * Nat.choose n 2) ≠ 0 := pow_ne_zero _ hQ0
  have ht := (hnum₁.mul hnum₂).div
    (((tendsto_const_nhds.mul hden₁).mul hden₂))
    (mul_ne_zero (mul_ne_zero htri one_ne_zero) one_ne_zero)
  have ht1 : Tendsto
      ((fun N : ℕ =>
          inverseParameterDeformation (q ^ 2)
            (1 / (a ^ 2 * q ^ 2) * (q ^ 2) ^ N) n *
            inverseParameterDeformation (q ^ 2)
            (1 * (q ^ 2) ^ N) n) /
        (fun N : ℕ => (q ^ 2) ^ (2 * Nat.choose n 2) *
          Upstream.finiteQPoch (q ^ 2 * (q ^ 2) ^ N) (q ^ 2) n *
          Upstream.finiteQPoch
            (a ^ 2 * q ^ 2 * q ^ 2 * (q ^ 2) ^ N) (q ^ 2) n))
      atTop (𝓝 1) := by
    simpa only [one_mul, mul_one,
      Entry_3_4_1.inverseParameterDeformation_zero_sq_div_triangular
        (q ^ 2) hQ0 n]
      using ht
  exact ht1.congr (fun N => by
    unfold cauchyRightPositiveCorrection342
    simp only [Pi.div_apply, pow_succ' (q ^ 2) N, div_eq_mul_inv,
      one_mul, mul_assoc, mul_comm, mul_left_comm])

open Filter Topology in
/-- At each fixed negative magnitude, the negative right Cauchy correction
for Entry 3.4.2 tends to one. -/
theorem tendsto_cauchyRightNegativeCorrection342_one
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => cauchyRightNegativeCorrection342 a q N m)
      atTop (𝓝 1) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hnum₁ := Entry_3_4_1.tendsto_inverseParameterDeformation_const_mul_qpow
    (q ^ 2) 1 hQ m
  have hnum₂ := Entry_3_4_1.tendsto_inverseParameterDeformation_const_mul_qpow
    (q ^ 2) (a ^ 2 * q ^ 2) hQ m
  have hden₁ := tendsto_finiteQPoch_parameter_qpow (q ^ 2) (q ^ 2) hQ m
  have hden₂ := tendsto_finiteQPoch_parameter_qpow
    (1 / (a ^ 2 * q ^ 2) * q ^ 2) (q ^ 2) hQ m
  have htri : (q ^ 2) ^ (2 * Nat.choose m 2) ≠ 0 := pow_ne_zero _ hQ0
  have ht := (hnum₁.mul hnum₂).div
    (((tendsto_const_nhds.mul hden₁).mul hden₂))
    (mul_ne_zero (mul_ne_zero htri one_ne_zero) one_ne_zero)
  have ht1 : Tendsto
      ((fun N : ℕ =>
          inverseParameterDeformation (q ^ 2) (1 * (q ^ 2) ^ N) m *
            inverseParameterDeformation (q ^ 2)
              (a ^ 2 * q ^ 2 * (q ^ 2) ^ N) m) /
        (fun N : ℕ => (q ^ 2) ^ (2 * Nat.choose m 2) *
          Upstream.finiteQPoch (q ^ 2 * (q ^ 2) ^ N) (q ^ 2) m *
          Upstream.finiteQPoch
            (1 / (a ^ 2 * q ^ 2) * q ^ 2 * (q ^ 2) ^ N)
            (q ^ 2) m))
      atTop (𝓝 1) := by
    simpa only [one_mul, mul_one,
      Entry_3_4_1.inverseParameterDeformation_zero_sq_div_triangular
        (q ^ 2) hQ0 m]
      using ht
  exact ht1.congr (fun N => by
    unfold cauchyRightNegativeCorrection342
    simp only [Pi.div_apply, pow_succ' (q ^ 2) N, div_eq_mul_inv,
      one_mul, mul_assoc, mul_comm, mul_left_comm])

/-! ## Shifted-prefix form of the right corrections

On the Cauchy triangle `n ≤ N`, the reversal identity
`inverseParameterDeformation_const_mul_qpow` converts each deformation
polynomial into a shifted finite q-Pochhammer product times a triangular
monomial.  The two monomials square to `Q^(2·(n choose 2))` and cancel the
explicit power in the denominator, leaving a quotient of four shifted
prefixes.  For Entry 3.4.2, `A₂ = a²Q` replaces Entry 3.4.1's `A = a²`. -/

theorem cauchyRightPositiveCorrection342_eq_shifted
    (a q : ℂ) (N n : ℕ) (hn : n ≤ N) (hq : q ≠ 0)
    (hdenQ : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n ≠ 0) :
    cauchyRightPositiveCorrection342 a q N n =
      (Upstream.finiteQPoch
          ((1 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n *
        Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n) /
      (Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n *
        Upstream.finiteQPoch
          ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have htri : (q ^ 2) ^ (2 * Nat.choose n 2) ≠ 0 := pow_ne_zero _ hQ0
  have hfirst := Entry_3_4_1.inverseParameterDeformation_const_mul_qpow
    (q ^ 2) (1 / (a ^ 2 * q ^ 2)) N n hn
  have hsecond := Entry_3_4_1.inverseParameterDeformation_const_mul_qpow
    (q ^ 2) 1 N n hn
  have hstart (c : ℂ) :
      c * (q ^ 2) ^ (N + 1 - n) = (c * q ^ 2) * (q ^ 2) ^ (N - n) := by
    have hi : N + 1 - n = N - n + 1 := by omega
    rw [hi, pow_succ']
    ring
  have hfirst' :
      inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N / (a ^ 2 * q ^ 2)) n =
        (-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2 *
          Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n := by
    have horbit : (q ^ 2) ^ N / (a ^ 2 * q ^ 2) =
        (1 / (a ^ 2 * q ^ 2)) * (q ^ 2) ^ N := by
      rw [div_eq_mul_inv, one_div]; ring
    rw [horbit, hfirst, hstart]
    congr 3
    field_simp
  have hsecond' :
      inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) n =
        (-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2 *
          Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n := by
    simpa [hstart] using hsecond
  have hsucc : (q ^ 2) ^ (N + 1) = q ^ 2 * (q ^ 2) ^ N := by rw [pow_succ']
  unfold cauchyRightPositiveCorrection342
  dsimp only
  rw [hfirst', hsecond', hsucc]
  have hsquare :
      ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
          ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) =
        (q ^ 2) ^ (2 * Nat.choose n 2) := by
    calc
      _ = ((-1 : ℂ) * (-1)) ^ n *
          (q ^ 2) ^ (Nat.choose n 2 + Nat.choose n 2) := by
            rw [mul_pow, pow_add]; ring
      _ = (q ^ 2) ^ (2 * Nat.choose n 2) := by
        norm_num; congr 1; omega
  rw [show
      ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2 *
          Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n) *
        ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2 *
          Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n) =
      (((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
        ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2)) *
        (Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n *
          Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n) by ring,
    hsquare]
  field_simp [htri, hdenQ]

theorem cauchyRightNegativeCorrection342_eq_shifted
    (a q : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0)
    (hdenQ : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m ≠ 0) :
    cauchyRightNegativeCorrection342 a q N m =
      (Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m *
        Upstream.finiteQPoch
          ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m) /
      (Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m *
        Upstream.finiteQPoch
          ((1 / a ^ 2) * (q ^ 2) ^ N) (q ^ 2) m) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have htri : (q ^ 2) ^ (2 * Nat.choose m 2) ≠ 0 := pow_ne_zero _ hQ0
  have hfirst := Entry_3_4_1.inverseParameterDeformation_const_mul_qpow
    (q ^ 2) 1 N m hm
  have hsecond := Entry_3_4_1.inverseParameterDeformation_const_mul_qpow
    (q ^ 2) (a ^ 2 * q ^ 2) N m hm
  have hstart (c : ℂ) :
      c * (q ^ 2) ^ (N + 1 - m) = (c * q ^ 2) * (q ^ 2) ^ (N - m) := by
    have hi : N + 1 - m = N - m + 1 := by omega
    rw [hi, pow_succ']
    ring
  have hfirst' :
      inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) m =
        (-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2 *
          Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m := by
    simpa [hstart] using hfirst
  have hsecond' :
      inverseParameterDeformation (q ^ 2) (a ^ 2 * q ^ 2 * (q ^ 2) ^ N) m =
        (-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2 *
          Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m := by
    simpa [hstart] using hsecond
  have hsucc : (q ^ 2) ^ (N + 1) = q ^ 2 * (q ^ 2) ^ N := by rw [pow_succ']
  unfold cauchyRightNegativeCorrection342
  dsimp only
  rw [hfirst', hsecond', hsucc]
  have hsquare :
      ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2) *
          ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2) =
        (q ^ 2) ^ (2 * Nat.choose m 2) := by
    calc
      _ = ((-1 : ℂ) * (-1)) ^ m *
          (q ^ 2) ^ (Nat.choose m 2 + Nat.choose m 2) := by
            rw [mul_pow, pow_add]; ring
      _ = (q ^ 2) ^ (2 * Nat.choose m 2) := by
        norm_num; congr 1; omega
  rw [show
      ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2 *
          Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m) *
        ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2 *
          Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m) =
      (((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2) *
        ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2)) *
        (Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m *
          Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m) by ring,
    hsquare]
  field_simp [htri, hdenQ]

/-! ## Uniform correction bounds -/

/-- The positive right correction for Entry 3.4.2 is uniformly bounded on
`n ≤ N`.  The shifted-prefix numerator families have starting parameters
`1/a²` and `Q`, while the denominator families start at `Q` (Euler) and
`a²Q² = a²q⁴` (the shifted Bailey product). -/
theorem exists_cauchyRightPositiveCorrection342_norm_bound
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hA₂Q : qPochhammerInfinity (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, n ≤ N →
      ‖cauchyRightPositiveCorrection342 a q N n‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hQinf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_shiftedFinitePoch_norm_bound (1 / a ^ 2) (q ^ 2) hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_norm_bound (q ^ 2) (q ^ 2) hQ
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hQ hQinf
  obtain ⟨C₄, hC₄0, hC₄⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) hQ hA₂Q
  refine ⟨C₁ * C₂ * C₃ * C₄,
    mul_nonneg (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0) hC₄0, ?_⟩
  intro N n hn
  have hfiniteQ : Chapter01.QGauss.DenominatorAdmissible (q ^ 2) (q ^ 2) :=
    fun k => Entry_3_4_1.finiteQPoch_ne_zero_of_infinity_ne_zero
      (q ^ 2) (q ^ 2) hQ hQinf k
  have hdenQ := Chapter01.QGauss.denominatorAdmissible_shift_pow
    (q ^ 2) (q ^ 2) hfiniteQ N n
  rw [cauchyRightPositiveCorrection342_eq_shifted
    a q N n hn hq (by simpa using hdenQ)]
  rw [div_eq_mul_inv, mul_inv_rev]
  simp only [norm_mul]
  calc
    (‖Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n‖) *
        (‖(Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n)⁻¹‖ *
          ‖(Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n)⁻¹‖) =
      ((‖Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - n)) (q ^ 2) n‖) *
        ‖(Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n)⁻¹‖) *
          ‖(Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ N) (q ^ 2) n)⁻¹‖ := by ring
    _ ≤ ((C₁ * C₂) * C₃) * C₄ :=
      mul_le_mul
        (mul_le_mul
          (mul_le_mul (hC₁ (N - n) n) (hC₂ (N - n) n)
            (norm_nonneg _) hC₁0)
          (hC₃ N n) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0))
        (hC₄ N n) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0)

/-- The negative right correction for Entry 3.4.2 is uniformly bounded on
`m ≤ N`.  The numerator starts at `Q` and `a²Q² = a²q⁴`, while the
denominator has `Q` (Euler) and `1/a²`. -/
theorem exists_cauchyRightNegativeCorrection342_norm_bound
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hQA₂ : qPochhammerInfinity (1 / a ^ 2) (q ^ 2) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, m ≤ N →
      ‖cauchyRightNegativeCorrection342 a q N m‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hQinf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_shiftedFinitePoch_norm_bound (q ^ 2) (q ^ 2) hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_norm_bound (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) hQ
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hQ hQinf
  obtain ⟨C₄, hC₄0, hC₄⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      (1 / a ^ 2) (q ^ 2) hQ hQA₂
  refine ⟨C₁ * C₂ * C₃ * C₄,
    mul_nonneg (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0) hC₄0, ?_⟩
  intro N m hm
  have hfiniteQ : Chapter01.QGauss.DenominatorAdmissible (q ^ 2) (q ^ 2) :=
    fun k => Entry_3_4_1.finiteQPoch_ne_zero_of_infinity_ne_zero
      (q ^ 2) (q ^ 2) hQ hQinf k
  have hdenQ := Chapter01.QGauss.denominatorAdmissible_shift_pow
    (q ^ 2) (q ^ 2) hfiniteQ N m
  rw [cauchyRightNegativeCorrection342_eq_shifted
    a q N m hm hq (by simpa using hdenQ)]
  rw [div_eq_mul_inv, mul_inv_rev]
  simp only [norm_mul]
  calc
    (‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m‖ *
          ‖Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m‖) *
        (‖(Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ N) (q ^ 2) m)⁻¹‖ *
          ‖(Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m)⁻¹‖) =
      ((‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m‖ *
          ‖Upstream.finiteQPoch ((a ^ 2 * q ^ 2 * q ^ 2) * (q ^ 2) ^ (N - m)) (q ^ 2) m‖) *
        ‖(Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) m)⁻¹‖) *
          ‖(Upstream.finiteQPoch ((1 / a ^ 2) * (q ^ 2) ^ N) (q ^ 2) m)⁻¹‖ := by ring
    _ ≤ ((C₁ * C₂) * C₃) * C₄ :=
      mul_le_mul
        (mul_le_mul
          (mul_le_mul (hC₁ (N - m) m) (hC₂ (N - m) m)
            (norm_nonneg _) hC₁0)
          (hC₃ N m) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0))
        (hC₄ N m) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0)

/-! ## Negative right deformation term for Entry 3.4.2 -/

/-- The negative-index right deformation term for Entry 3.4.2.
Parallels Entry 3.4.1's `rightNegativeDeformationTerm` with `A₂ = a²Q`. -/
noncomputable def rightNegativeDeformationTerm342
    (a q t : ℂ) (m : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  Upstream.finiteQPoch (-Q ^ 2 / a) Q m /
      (Upstream.finiteQPoch (-Q / a) Q m *
        Upstream.finiteQPoch (Q ^ 2 * t) Q m) *
    (-(a⁻¹ ^ 3 * Q⁻¹ ^ 3)) ^ m *
    inverseParameterDeformation Q (A₂ * t) m *
    Q ^ (m ^ 2)

/-! ## Pochhammer nonvanishing from the theta condition -/

private theorem thetaProduct_factors_ne_zero
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) ≠ 0 ∧
      qPochhammerInfinity (-a) (q ^ 2) ≠ 0 ∧
        qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 := by
  have ha := hsource.2
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  have hab : q ^ 2 / a ≠ 0 := div_ne_zero (pow_ne_zero 2 hq) ha
  have hbase : q ^ 2 / a * a = q ^ 2 := by field_simp [ha]
  have hnorm : ‖q ^ 2 / a * a‖ < 1 := by rwa [hbase]
  have htheta := hden.2.2.2.2.2
  rw [ramanujanTheta_eq_thetaProduct (q ^ 2 / a) a hab ha hnorm] at htheta
  unfold ramanujanThetaProduct at htheta
  rw [hbase] at htheta
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htheta).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htheta).1).2,
    (mul_ne_zero_iff.mp htheta).2⟩

private theorem pochNegA_ne_zero
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a) (q ^ 2) ≠ 0 :=
  (thetaProduct_factors_ne_zero hsource hq hden).2.1

private theorem pochNegQ2A_ne_zero
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-(q ^ 2) / a) (q ^ 2) ≠ 0 := by
  have h := (thetaProduct_factors_ne_zero hsource hq hden).1
  convert h using 2 <;> (try rfl)
  ring

/-! ## Zero-extended radius terms and Tannery limits -/

noncomputable def rightPositiveRadiusTerm342
    (a q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    rightDeformationTerm342 a q 0 n *
      cauchyRightPositiveCorrection342 a q N n
  else 0

noncomputable def rightNegativeRadiusTerm342
    (a q : ℂ) (N r : ℕ) : ℂ :=
  if r < N then
    rightNegativeDeformationTerm342 a q 0 (r + 1) *
      cauchyRightNegativeCorrection342 a q N (r + 1)
  else 0

/-! ## Summability via theta comparison -/

private theorem rightDeformationTerm342_zero_eq_341
    (a q : ℂ) (n : ℕ) :
    rightDeformationTerm342 a q 0 n =
      Entry_3_4_1.rightDeformationTerm a q 0 n := by
  unfold rightDeformationTerm342 Entry_3_4_1.rightDeformationTerm
  simp only [mul_zero, finiteQPoch_zero_eq_one, mul_one]
  ring

theorem rightDeformationTerm342_zero_summable
    {a q : ℂ} (hsource : sourceDomain a q) (_hq : q ≠ 0)
    (_hden : DenominatorAdmissible a q)
    (hpoch_nega : qPochhammerInfinity (-a) (q ^ 2) ≠ 0) :
    Summable (fun n : ℕ => rightDeformationTerm342 a q 0 n) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  have hfin : ∀ n, Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0 :=
    fun n => Entry_3_4_1.finiteQPoch_ne_zero_of_infinity_ne_zero
      (-a) (q ^ 2) hQ hpoch_nega n
  have ha1 : 1 + a ≠ 0 := by
    intro h; apply hfin 1
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero, one_mul,
      pow_zero, mul_one, show 1 - -a = 1 + a from by ring, h]
  have hsource1 : Entry_3_4_1.sourceDomain a q := ⟨hsource.1, hsource.2⟩
  obtain ⟨hfirst, hsecond⟩ := Entry_3_4_1.thetaComponentsSummable hsource1
  have htheta : Summable (Entry_3_4_1.baileyThetaTerm a q) := by
    unfold ThetaSummable at hfirst hsecond
    unfold Entry_3_4_1.baileyThetaTerm
    exact hfirst.add (hsecond.mul_left a)
  have hsplit := (summable_int_iff_summable_nat_and_neg.mp htheta).1
  have hident : ∀ n,
      Entry_3_4_1.rightDeformationTerm a q 0 n =
        Entry_3_4_1.baileyThetaTerm a q (n : ℤ) / (1 + a) :=
    Entry_3_4_1.rightDeformationTerm_zero_eq_baileyThetaTerm_natCast
      a q hsource.2 ha1 hfin
  exact ((hsplit.div_const (1 + a)).congr fun n => (hident n).symm).congr
    fun n => (rightDeformationTerm342_zero_eq_341 a q n).symm

theorem rightNegativeDeformationTerm342_zero_summable
    {a q : ℂ} (hsource : sourceDomain a q) (_hq : q ≠ 0)
    (_hden : DenominatorAdmissible a q)
    (hpoch_negQa : qPochhammerInfinity (-(q ^ 2) / a) (q ^ 2) ≠ 0) :
    Summable
      (fun r : ℕ => rightNegativeDeformationTerm342 a q 0 (r + 1)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  set c := a⁻¹ ^ 3 * (q ^ 2)⁻¹ ^ 3 with hcdef
  have htheta := summable_thetaNatTerm c (q ^ 2) hQ
  obtain ⟨C_num, hCnum0, hCnum⟩ :=
    exists_shiftedFinitePoch_norm_bound (-(q ^ 2) ^ 2 / a) (q ^ 2) hQ
  obtain ⟨C_den, hCden0, hCden⟩ :=
    Entry_3_4_1.exists_shiftedFinitePoch_inv_norm_bound
      (-(q ^ 2) / a) (q ^ 2) hQ hpoch_negQa
  set C := C_num * C_den with hCdef2
  have hpoch_ratio_bound : ∀ m,
      ‖Upstream.finiteQPoch (-(q ^ 2) ^ 2 / a) (q ^ 2) m /
          Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m‖ ≤ C := by
    intro m
    rw [norm_div]
    have h1 : ‖Upstream.finiteQPoch (-(q ^ 2) ^ 2 / a) (q ^ 2) m‖ ≤
        C_num := by
      have := hCnum 0 m; simp only [pow_zero, mul_one] at this; exact this
    have h2 : ‖Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m‖⁻¹ ≤
        C_den := by
      rw [← norm_inv]
      have := hCden 0 m; simp only [pow_zero, mul_one] at this; exact this
    exact le_trans (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) hCnum0)
      (le_of_eq rfl)
  apply Summable.of_norm_bounded (g := fun r => C * ‖thetaNatTerm c (q ^ 2) (r + 1)‖)
    ((htheta.comp_injective (fun _ _ h => by omega)).norm.mul_left C)
  intro r
  set m := r + 1
  unfold rightNegativeDeformationTerm342
  simp only [mul_zero, finiteQPoch_zero_eq_one, mul_one,
    inverseParameterDeformation_at_zero]
  have hsign : (-(a⁻¹ ^ 3 * (q ^ 2)⁻¹ ^ 3)) ^ m * (-1 : ℂ) ^ m =
      c ^ m := by
    rw [← mul_pow]; congr 1; rw [hcdef]; ring
  have hrewrite : Upstream.finiteQPoch (-(q ^ 2) ^ 2 / a) (q ^ 2) m /
        Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m *
        (-(a⁻¹ ^ 3 * (q ^ 2)⁻¹ ^ 3)) ^ m *
        ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2) *
        (q ^ 2) ^ (m ^ 2) =
      (Upstream.finiteQPoch (-(q ^ 2) ^ 2 / a) (q ^ 2) m /
        Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m) *
        (c ^ m * (q ^ 2) ^ Nat.choose m 2) *
        (q ^ 2) ^ (m ^ 2) := by
    rw [← hsign]
    ring
  rw [hrewrite]
  calc ‖_‖ ≤ ‖(Upstream.finiteQPoch (-(q ^ 2) ^ 2 / a) (q ^ 2) m /
        Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m) *
        (c ^ m * (q ^ 2) ^ Nat.choose m 2)‖ *
      ‖(q ^ 2) ^ (m ^ 2)‖ := norm_mul_le _ _
    _ ≤ (‖Upstream.finiteQPoch (-(q ^ 2) ^ 2 / a) (q ^ 2) m /
          Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) m‖ *
        ‖c ^ m * (q ^ 2) ^ Nat.choose m 2‖) *
        ‖(q ^ 2) ^ (m ^ 2)‖ := by
      gcongr; exact norm_mul_le _ _
    _ ≤ C * ‖c ^ m * (q ^ 2) ^ Nat.choose m 2‖ * 1 := by
      gcongr
      · exact hpoch_ratio_bound m
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hQ.le
    _ = C * ‖thetaNatTerm c (q ^ 2) m‖ := by
      rw [mul_one]
      congr 1

open Filter Topology in
/-- At fixed nonnegative index, the positive right zero extension
eventually enters the triangle and its correction tends to one. -/
theorem tendsto_rightPositiveRadiusTerm342
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqnorm : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => rightPositiveRadiusTerm342 a q N n)
      atTop (nhds (rightDeformationTerm342 a q 0 n)) := by
  have ht : Tendsto
      (fun N : ℕ => rightDeformationTerm342 a q 0 n *
        cauchyRightPositiveCorrection342 a q N n)
      atTop (nhds (rightDeformationTerm342 a q 0 n * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyRightPositiveCorrection342_one a q ha hq hqnorm n)
  have ht' : Tendsto
      (fun N : ℕ => rightDeformationTerm342 a q 0 n *
        cauchyRightPositiveCorrection342 a q N n)
      atTop (nhds (rightDeformationTerm342 a q 0 n)) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  simp [rightPositiveRadiusTerm342, hN]

open Filter Topology in
/-- At fixed negative coordinate, the reflected right zero extension
eventually enters the triangle and its correction tends to one. -/
theorem tendsto_rightNegativeRadiusTerm342
    (a q : ℂ) (hq : q ≠ 0) (hqnorm : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ => rightNegativeRadiusTerm342 a q N r)
      atTop (nhds (rightNegativeDeformationTerm342 a q 0 (r + 1))) := by
  have ht : Tendsto
      (fun N : ℕ => rightNegativeDeformationTerm342 a q 0 (r + 1) *
        cauchyRightNegativeCorrection342 a q N (r + 1))
      atTop (nhds (rightNegativeDeformationTerm342 a q 0 (r + 1) * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyRightNegativeCorrection342_one a q hq hqnorm (r + 1))
  have ht' : Tendsto
      (fun N : ℕ => rightNegativeDeformationTerm342 a q 0 (r + 1) *
        cauchyRightNegativeCorrection342 a q N (r + 1))
      atTop (nhds (rightNegativeDeformationTerm342 a q 0 (r + 1))) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop r] with N hN
  simp [rightNegativeRadiusTerm342, hN]

open Filter Topology in
/-- The positive right block satisfies Tannery's hypotheses with the
absolutely summable endpoint deformation as majorant. -/
theorem tendsto_rightPositiveRadiusSum342
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hA₂Q : qPochhammerInfinity (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) ≠ 0) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        rightDeformationTerm342 a q 0 n *
          cauchyRightPositiveCorrection342 a q N n)
      atTop (nhds (∑' n : ℕ, rightDeformationTerm342 a q 0 n)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyRightPositiveCorrection342_norm_bound
      a q hq hsource.1 hA₂Q
  have hpoch_nega : qPochhammerInfinity (-a) (q ^ 2) ≠ 0 :=
    pochNegA_ne_zero hsource hq hden
  have hsum := rightDeformationTerm342_zero_summable
    hsource hq hden hpoch_nega
  have hbound : Summable
      (fun n : ℕ => C * ‖rightDeformationTerm342 a q 0 n‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖rightPositiveRadiusTerm342 a q N n‖ ≤
        C * ‖rightDeformationTerm342 a q 0 n‖ :=
    Eventually.of_forall fun N n => by
      by_cases hn : n ≤ N
      · rw [rightPositiveRadiusTerm342, if_pos hn, norm_mul]
        calc
          ‖rightDeformationTerm342 a q 0 n‖ *
                ‖cauchyRightPositiveCorrection342 a q N n‖ ≤
              ‖rightDeformationTerm342 a q 0 n‖ * C :=
            mul_le_mul_of_nonneg_left (hC N n hn) (norm_nonneg _)
          _ = C * ‖rightDeformationTerm342 a q 0 n‖ := mul_comm _ _
      · rw [rightPositiveRadiusTerm342, if_neg hn, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_rightPositiveRadiusTerm342 a q hsource.2 hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' n : ℕ, rightPositiveRadiusTerm342 a q N n) =
        ∑ n ∈ Finset.range (N + 1),
          rightDeformationTerm342 a q 0 n *
            cauchyRightPositiveCorrection342 a q N n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [rightPositiveRadiusTerm342, if_pos]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    · intro n hn
      rw [rightPositiveRadiusTerm342, if_neg]
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

open Filter Topology in
/-- Tannery's theorem on the reflected right half. -/
theorem tendsto_rightNegativeRadiusSum342
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hQA₂ : qPochhammerInfinity (1 / a ^ 2) (q ^ 2) ≠ 0) :
    Tendsto
      (fun N : ℕ => ∑ r ∈ Finset.range N,
        rightNegativeDeformationTerm342 a q 0 (r + 1) *
          cauchyRightNegativeCorrection342 a q N (r + 1))
      atTop
        (nhds (∑' r : ℕ,
          rightNegativeDeformationTerm342 a q 0 (r + 1))) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyRightNegativeCorrection342_norm_bound
      a q hq hsource.1 hQA₂
  have hpoch_negQa : qPochhammerInfinity (-(q ^ 2) / a) (q ^ 2) ≠ 0 :=
    pochNegQ2A_ne_zero hsource hq hden
  have hsum := rightNegativeDeformationTerm342_zero_summable
    hsource hq hden hpoch_negQa
  have hbound : Summable
      (fun r : ℕ => C *
        ‖rightNegativeDeformationTerm342 a q 0 (r + 1)‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
      ‖rightNegativeRadiusTerm342 a q N r‖ ≤
        C * ‖rightNegativeDeformationTerm342 a q 0 (r + 1)‖ :=
    Eventually.of_forall fun N r => by
      by_cases hr : r < N
      · have hm : r + 1 ≤ N := by omega
        rw [rightNegativeRadiusTerm342, if_pos hr, norm_mul]
        calc
          ‖rightNegativeDeformationTerm342 a q 0 (r + 1)‖ *
                ‖cauchyRightNegativeCorrection342 a q N (r + 1)‖ ≤
              ‖rightNegativeDeformationTerm342 a q 0 (r + 1)‖ * C :=
            mul_le_mul_of_nonneg_left (hC N (r + 1) hm) (norm_nonneg _)
          _ = C * ‖rightNegativeDeformationTerm342 a q 0 (r + 1)‖ :=
            mul_comm _ _
      · rw [rightNegativeRadiusTerm342, if_neg hr, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_rightNegativeRadiusTerm342 a q hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' r : ℕ, rightNegativeRadiusTerm342 a q N r) =
        ∑ r ∈ Finset.range N,
          rightNegativeDeformationTerm342 a q 0 (r + 1) *
            cauchyRightNegativeCorrection342 a q N (r + 1) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [rightNegativeRadiusTerm342, if_pos (Finset.mem_range.mp hr)]
    · intro r hr
      rw [rightNegativeRadiusTerm342, if_neg]
      simpa [Finset.mem_range] using hr
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

end RNotes.PartII.Chapter03.Entry_3_4_2


