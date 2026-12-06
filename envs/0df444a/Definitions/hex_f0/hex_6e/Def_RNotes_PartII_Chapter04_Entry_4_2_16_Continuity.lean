-- Prove2me | Definitions.hex_f0.hex_6e.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Continuity
-- name    : RNotes_PartII_Chapter04_Entry_4_2_16_Continuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:55:51.031243+00:00
-- url     : https://prove2.me/theorems/f06e1dbb-a9a7-5ef7-90c0-af415dab7cfe
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_16_Continuity
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_16_Continuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_16_Continuity of the rnote repository at 10f18208.

import Definitions.hex_b3.hex_b2.Def_RNotes_PartII_Chapter04_Entry_4_2_16
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.16: removal of Watson's auxiliary exceptional set

The finite Watson limit proves Entry 4.2.16 only where several numerator
products are nonzero.  To remove those proof-only exclusions without crossing
the genuine poles of the source series, this file first multiplies both sides
by the two denominator products `(-a*q;q)_∞` and `(-b*q;q)_∞`.  Finite-prefix
factorization then replaces every varying reciprocal finite product by a
shifted infinite tail.  The resulting identity is entire in `a` and `b`, so
two countable-density arguments recover the full corrected source domain.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_16

open RNotes
open Filter Topology
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open scoped BigOperators

/-! ## Denominator-cleared source identity -/

/-- The infinite product associated with the genuine denominator family
`(-x*q;q)_n`. -/
noncomputable def denominatorInfinity (x q : ℂ) : ℂ :=
  qPochhammerInfinity (-x * q) q

/-- The infinite tail left after removing the first `n` factors of
`(-x*q;q)_∞`. -/
noncomputable def denominatorTail (x q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((-x * q) * q ^ n) q

/-- Finite-prefix factorization of a genuine denominator product. -/
theorem denominatorInfinity_eq_finite_mul_tail
    (x q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    denominatorInfinity x q =
      Upstream.finiteQPoch (-x * q) q n * denominatorTail x q n := by
  exact qPochhammerInfinity_eq_finite_mul_shift (-x * q) q hq n

/-- Multiplication by both denominator products turns a left summand into
a polynomial weight times two shifted infinite tails. -/
noncomputable def clearedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * b ^ n * q ^ (n ^ 2) *
    denominatorTail a q n * denominatorTail b q n

/-- The denominator-cleared left series, defined globally in both source
parameters. -/
noncomputable def clearedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a b q n

/-- The denominator-cleared corrected right summand.  Its only remaining
quotient is the Euler factor `(q;q)_n`, which is independent of `a,b` and
nonzero throughout the chapter disk. -/
noncomputable def clearedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  vwpContinuation (a * b) q n *
      Upstream.finiteQPoch (-a) q n *
      Upstream.finiteQPoch (-b) q n *
      (-1 : ℂ) ^ n * a ^ n * b ^ n * q ^ sourceExponent n *
      denominatorTail a q n * denominatorTail b q n /
    Upstream.finiteQPoch q q n

/-- The denominator-cleared corrected right series, with no
parameter-dependent quotient remaining. -/
noncomputable def clearedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedRightTerm a b q n

@[simp] theorem clearedLeftTerm_zero (a b q : ℂ) :
    clearedLeftTerm a b q 0 =
      denominatorInfinity a q * denominatorInfinity b q := by
  simp [clearedLeftTerm, denominatorTail, denominatorInfinity]

@[simp] theorem clearedRightTerm_zero (a b q : ℂ) :
    clearedRightTerm a b q 0 =
      denominatorInfinity a q * denominatorInfinity b q := by
  simp [clearedRightTerm, denominatorTail, denominatorInfinity,
    vwpContinuation, Upstream.finiteQPoch, sourceExponent,
    Entry_4_2_3.sourceExponent, RNotesQseries.triangular]

/-- The globally regular identity obtained by clearing exactly the two
genuine source denominator families. -/
noncomputable def clearedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * b * q) q * clearedLeftSeries a b q =
    clearedRightSeries a b q

theorem denominatorInfinity_mul_leftTerm
    (a b q : ℂ) (hdom : correctedDomain a b q) (n : ℕ) :
    denominatorInfinity a q * denominatorInfinity b q * leftTerm a b q n =
      clearedLeftTerm a b q n := by
  rw [denominatorInfinity_eq_finite_mul_tail a q hdom.1 n,
    denominatorInfinity_eq_finite_mul_tail b q hdom.1 n]
  unfold leftTerm clearedLeftTerm
  simp only [div_eq_mul_inv, mul_inv_rev]
  have haCancel : Upstream.finiteQPoch (-a * q) q n *
      (Upstream.finiteQPoch (-a * q) q n)⁻¹ = 1 :=
    mul_inv_cancel₀ (hdom.2.1 n)
  have hbCancel : Upstream.finiteQPoch (-b * q) q n *
      (Upstream.finiteQPoch (-b * q) q n)⁻¹ = 1 :=
    mul_inv_cancel₀ (hdom.2.2 n)
  calc
    _ = a ^ n * b ^ n * q ^ n ^ 2 * denominatorTail a q n *
        denominatorTail b q n *
        (Upstream.finiteQPoch (-a * q) q n *
          (Upstream.finiteQPoch (-a * q) q n)⁻¹) *
        (Upstream.finiteQPoch (-b * q) q n *
          (Upstream.finiteQPoch (-b * q) q n)⁻¹) := by ring
    _ = _ := by rw [haCancel, hbCancel]; ring

theorem denominatorInfinity_mul_correctedRightTerm
    (a b q : ℂ) (hdom : correctedDomain a b q) (n : ℕ) :
    denominatorInfinity a q * denominatorInfinity b q *
        correctedRightTerm a b q n = clearedRightTerm a b q n := by
  rw [denominatorInfinity_eq_finite_mul_tail a q hdom.1 n,
    denominatorInfinity_eq_finite_mul_tail b q hdom.1 n]
  unfold correctedRightTerm clearedRightTerm
  simp only [div_eq_mul_inv, mul_inv_rev]
  have haCancel : Upstream.finiteQPoch (-a * q) q n *
      (Upstream.finiteQPoch (-a * q) q n)⁻¹ = 1 :=
    mul_inv_cancel₀ (hdom.2.1 n)
  have hbCancel : Upstream.finiteQPoch (-b * q) q n *
      (Upstream.finiteQPoch (-b * q) q n)⁻¹ = 1 :=
    mul_inv_cancel₀ (hdom.2.2 n)
  calc
    _ = vwpContinuation (a * b) q n *
        Upstream.finiteQPoch (-a) q n *
        Upstream.finiteQPoch (-b) q n * (-1 : ℂ) ^ n *
        a ^ n * b ^ n * q ^ sourceExponent n * denominatorTail a q n *
        denominatorTail b q n * (Upstream.finiteQPoch q q n)⁻¹ *
        (Upstream.finiteQPoch (-a * q) q n *
          (Upstream.finiteQPoch (-a * q) q n)⁻¹) *
        (Upstream.finiteQPoch (-b * q) q n *
          (Upstream.finiteQPoch (-b * q) q n)⁻¹) := by ring
    _ = _ := by rw [haCancel, hbCancel]; ring

theorem denominatorInfinity_mul_leftSeries
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    denominatorInfinity a q * denominatorInfinity b q * leftSeries a b q =
      clearedLeftSeries a b q := by
  unfold leftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (denominatorInfinity_mul_leftTerm a b q hdom)

theorem denominatorInfinity_mul_correctedRightSeries
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    denominatorInfinity a q * denominatorInfinity b q *
        correctedRightSeries a b q = clearedRightSeries a b q := by
  unfold correctedRightSeries clearedRightSeries
  rw [← tsum_mul_left]
  exact tsum_congr (denominatorInfinity_mul_correctedRightTerm a b q hdom)

theorem denominatorInfinity_ne_zero
    (x q : ℂ) (hq : ‖q‖ < 1)
    (hx : ∀ n : ℕ, Upstream.finiteQPoch (-x * q) q n ≠ 0) :
    denominatorInfinity x q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch (-x * q) q hq hx

/-- The numerator product `(a*b*q;q)_∞` can vanish on the corrected domain.
This regression witness rules out cancelling that product in the cleared
identity. -/
theorem correctedDomain_allows_zero_numerator_product :
    correctedDomain 2 1 (1 / 2) ∧
      qPochhammerInfinity (2 * 1 * (1 / 2)) (1 / 2) = 0 := by
  constructor
  · refine ⟨by norm_num [printedDomain, Complex.norm_real], ?_, ?_⟩
    · intro n
      simpa using finiteQPoch_neg_one_ne_zero (1 / 2)
        (by norm_num [Complex.norm_real]) n
    · intro n
      exact finiteQPoch_ne_zero_of_norm_lt_one (-(1 : ℂ) * (1 / 2))
        (1 / 2) (by norm_num [Complex.norm_real])
        (by norm_num [Complex.norm_real]) n
  · unfold qPochhammerInfinity
    apply tprod_of_exists_eq_zero
    exact ⟨0, by norm_num [qPochhammerFactor]⟩

/-- At the same zero of the numerator product, both genuine clearing factors
remain nonzero.  Thus the cleared proof cannot hide a cancellation of the
numerator product. -/
theorem zero_numerator_product_has_nonzero_clearing_factor :
    qPochhammerInfinity (2 * 1 * (1 / 2)) (1 / 2) = 0 ∧
      denominatorInfinity 2 (1 / 2) * denominatorInfinity 1 (1 / 2) ≠ 0 := by
  refine ⟨correctedDomain_allows_zero_numerator_product.2, ?_⟩
  have hdom := correctedDomain_allows_zero_numerator_product.1
  exact mul_ne_zero
    (denominatorInfinity_ne_zero 2 (1 / 2) hdom.1 hdom.2.1)
    (denominatorInfinity_ne_zero 1 (1 / 2) hdom.1 hdom.2.2)

/-- Clearing the genuine denominator products is equivalent to the corrected
identity precisely on the corrected source domain.  The numerator product
`(a*b*q;q)_∞` is never cancelled. -/
theorem correctedStatement_iff_clearedStatement
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    correctedStatement a b q ↔ clearedStatement a b q := by
  let C := denominatorInfinity a q * denominatorInfinity b q
  have hC : C ≠ 0 := mul_ne_zero
    (denominatorInfinity_ne_zero a q hdom.1 hdom.2.1)
    (denominatorInfinity_ne_zero b q hdom.1 hdom.2.2)
  have hleft : C * leftSeries a b q = clearedLeftSeries a b q := by
    exact denominatorInfinity_mul_leftSeries a b q hdom
  have hright : C * correctedRightSeries a b q =
      clearedRightSeries a b q := by
    exact denominatorInfinity_mul_correctedRightSeries a b q hdom
  constructor
  · intro h
    unfold correctedStatement at h
    unfold clearedStatement
    rw [← hleft, ← hright]
    calc
      qPochhammerInfinity (a * b * q) q * (C * leftSeries a b q) =
          C * (qPochhammerInfinity (a * b * q) q * leftSeries a b q) := by
            ring
      _ = C * correctedRightSeries a b q := by rw [h]
  · intro h
    unfold clearedStatement at h
    unfold correctedStatement
    apply mul_left_cancel₀ hC
    calc
      C * (qPochhammerInfinity (a * b * q) q * leftSeries a b q) =
          qPochhammerInfinity (a * b * q) q * clearedLeftSeries a b q := by
            rw [← hleft]
            ring
      _ = clearedRightSeries a b q := h
      _ = C * correctedRightSeries a b q := hright.symm

/-! ## Continuity of the cleared left side -/

/-- A shifted denominator tail is entire in its source parameter. -/
theorem continuous_denominatorTail_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Continuous (fun x : ℂ => denominatorTail x q n) := by
  have h := Entry_4_2_1.continuous_aqPochhammerInfinity q hq
  have hin : Continuous (fun x : ℂ => -x * q ^ n) :=
    continuous_id.neg.mul continuous_const
  have hcomp := h.comp hin
  simpa [Function.comp_def, denominatorTail, mul_assoc, mul_comm,
    mul_left_comm] using hcomp

/-- Shifted denominator tails are uniformly bounded when the parameter lies
in a closed ball, uniformly also in the shift index.  Compactness supplies
the bound after the contraction `x ↦ x*q^n`. -/
theorem exists_denominatorTail_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖x‖ ≤ R →
      ∀ n : ℕ, ‖denominatorTail x q n‖ ≤ C := by
  have hcont : Continuous (fun x : ℂ => denominatorInfinity x q) := by
    have h := Entry_4_2_1.continuous_aqPochhammerInfinity q hq
    have hcomp := h.comp continuous_neg
    simpa [Function.comp_def, denominatorInfinity, mul_assoc] using hcomp
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hcont.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x hx n => ?_⟩
  have hpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hmem : x * q ^ n ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg x) hpow).trans hx
  have hbound := hC (x * q ^ n) hmem
  have heq : denominatorTail x q n =
      denominatorInfinity (x * q ^ n) q := by
    simp [denominatorTail, denominatorInfinity, mul_assoc, mul_comm]
  rw [heq]
  exact hbound.trans (le_max_right _ _)

/-- After clearing the genuine finite-product denominators, the left series
is entire in either source parameter.  The quadratic q-weight dominates the
uniformly bounded shifted tails on every compact parameter ball. -/
theorem continuous_clearedLeftSeries_parameter
    (b q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => clearedLeftSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := R * ‖b‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := mul_nonneg hR0 (norm_nonneg b)
  obtain ⟨Ca, hCa0, hCa⟩ :=
    exists_denominatorTail_norm_bound q hq R hR0
  obtain ⟨Cb, hCb0, hCb⟩ :=
    exists_denominatorTail_norm_bound q hq ‖b‖ (norm_nonneg b)
  have hmajor : Summable (fun n : ℕ =>
      (Ca * Cb) * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left (Ca * Cb)
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedLeftTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold clearedLeftTerm
      exact (((((continuous_id.pow n).mul continuous_const).mul
        continuous_const).mul
        (continuous_denominatorTail_parameter q hq n)).mul
        continuous_const).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have hpow : ‖x‖ ^ n * ‖b‖ ^ n ≤ K ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hxR (norm_nonneg b)) n
      have htails :
          ‖denominatorTail x q n‖ * ‖denominatorTail b q n‖ ≤ Ca * Cb :=
        mul_le_mul (hCa x hxR n) (hCb b (le_refl _) n)
          (norm_nonneg _) hCa0
      rw [clearedLeftTerm, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_pow]
      calc
        ‖x‖ ^ n * ‖b‖ ^ n * ‖q ^ n ^ 2‖ *
              ‖denominatorTail x q n‖ * ‖denominatorTail b q n‖ =
            (‖x‖ ^ n * ‖b‖ ^ n) * ‖q ^ n ^ 2‖ *
              (‖denominatorTail x q n‖ * ‖denominatorTail b q n‖) := by ring
        _ ≤ K ^ n * ‖q ^ n ^ 2‖ * (Ca * Cb) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) htails
            (by positivity) (by positivity)
        _ = (Ca * Cb) * (K ^ n * ‖q ^ n ^ 2‖) := by ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem clearedLeftTerm_swap (a b q : ℂ) (n : ℕ) :
    clearedLeftTerm a b q n = clearedLeftTerm b a q n := by
  unfold clearedLeftTerm
  ring

theorem clearedLeftSeries_swap (a b q : ℂ) :
    clearedLeftSeries a b q = clearedLeftSeries b a q := by
  exact tsum_congr (clearedLeftTerm_swap a b q)

theorem continuous_clearedLeftSeries_secondParameter
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun b : ℂ => clearedLeftSeries a b q) := by
  convert continuous_clearedLeftSeries_parameter a q hq using 1 <;> (try with_reducible rfl)
  funext b
  exact clearedLeftSeries_swap a b q

/-! ## Continuity of the cleared right side -/

/-- The polynomial very-well-poised continuation has an exponential bound
uniform on a parameter disk. -/
theorem norm_vwpContinuation_le
    (A q : ℂ) (R : ℝ) (hR : 0 ≤ R) (hA : ‖A‖ ≤ R)
    (hq : ‖q‖ < 1) (n : ℕ) :
    ‖vwpContinuation A q n‖ ≤
      (1 + R) * (1 + R * ‖q‖) ^ n := by
  cases n with
  | zero =>
      simp [vwpContinuation]
      positivity
  | succ n =>
      have hpoch := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        q q A R hq hR hA n
      have hqpow : ‖q ^ (2 * (n + 1))‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖1 - A * q ^ (2 * (n + 1))‖ ≤ 1 + R := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖A * q ^ (2 * (n + 1))‖ := norm_sub_le _ _
          _ ≤ 1 + R := by
            rw [norm_one, norm_mul]
            have hmul := mul_le_mul hA hqpow (norm_nonneg _) hR
            linarith
      have hbase : 1 ≤ 1 + R * ‖q‖ := by
        nlinarith [mul_nonneg hR (norm_nonneg q)]
      have hpow : (1 + R * ‖q‖) ^ n ≤
          (1 + R * ‖q‖) ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hbase
      rw [vwpContinuation, norm_mul]
      calc
        _ ≤ (1 + R) * (1 + R * ‖q‖) ^ n :=
          mul_le_mul hfactor hpoch (norm_nonneg _) (by positivity)
        _ ≤ (1 + R) * (1 + R * ‖q‖) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The denominator-cleared right series is entire in either source
parameter.  Finite numerator products grow only exponentially on compact
parameter disks, while the quadratic source exponent supplies normal
convergence through the theta majorant from Entry 4.2.3. -/
theorem continuous_clearedRightSeries_parameter
    (b q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => clearedRightSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let RA : ℝ := R * ‖b‖
  let Bv : ℝ := 1 + RA * ‖q‖
  let Bx : ℝ := 1 + R
  let K : ℝ := Bv * Bx * R * ‖b‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRA0 : 0 ≤ RA := mul_nonneg hR0 (norm_nonneg b)
  have hBv0 : 0 ≤ Bv := by dsimp [Bv]; positivity
  have hBx0 : 0 ≤ Bx := by dsimp [Bx]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-b) q hq
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg (Upstream.finiteQPoch (-b) q 0)).trans (hCb 0)
  obtain ⟨CaTail, hCaTail0, hCaTail⟩ :=
    exists_denominatorTail_norm_bound q hq R hR0
  obtain ⟨CbTail, hCbTail0, hCbTail⟩ :=
    exists_denominatorTail_norm_bound q hq ‖b‖ (norm_nonneg b)
  have hEulerInf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEulerInf
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  let D : ℝ := (1 + RA) * Cb * CaTail * CbTail * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let z : ℂ := (K : ℂ) * q ^ 2
  have hmajor : Summable (fun n : ℕ =>
      D * ‖thetaNatTerm z (q ^ 3) n‖) :=
    (summable_thetaNatTerm z (q ^ 3) hq3).norm.mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedRightTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold clearedRightTerm
      have hv : Continuous (fun x : ℂ => vwpContinuation (x * b) q n) :=
        (continuous_vwpContinuation q n).comp (continuous_id.mul continuous_const)
      have hp : Continuous (fun x : ℂ => Upstream.finiteQPoch (-x) q n) :=
        (RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter
          q n).comp continuous_neg
      exact (((((((((hv.mul hp).mul continuous_const).mul continuous_const).mul
        (continuous_id.pow n)).mul continuous_const).mul continuous_const).mul
        (continuous_denominatorTail_parameter q hq n)).mul
        continuous_const).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hA : ‖x * b‖ ≤ RA := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hxR (norm_nonneg b)
      have hvwp := norm_vwpContinuation_le (x * b) q RA hRA0 hA hq n
      have hxPoch := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        (-1) q x R hq hR0 hxR n
      have hxPoch' : ‖Upstream.finiteQPoch (-x) q n‖ ≤ Bx ^ n := by
        convert hxPoch using 1 <;> (try rfl) <;> simp [Bx]
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have hexponential :
          Bv ^ n * Bx ^ n * R ^ n * ‖b‖ ^ n = K ^ n := by
        dsimp [K]
        rw [mul_pow, mul_pow, mul_pow]
      have htheta := congrArg norm
        (Entry_4_2_3.sourceWeight_eq_theta (K : ℂ) q n)
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hK0] at htheta
      have hnum :
          ‖vwpContinuation (x * b) q n‖ *
              ‖Upstream.finiteQPoch (-x) q n‖ *
              ‖Upstream.finiteQPoch (-b) q n‖ * ‖x‖ ^ n * ‖b‖ ^ n ≤
            (1 + RA) * Cb * K ^ n := by
        have h1 :
            ‖vwpContinuation (x * b) q n‖ *
                ‖Upstream.finiteQPoch (-x) q n‖ ≤
              ((1 + RA) * Bv ^ n) * Bx ^ n :=
          mul_le_mul hvwp hxPoch' (norm_nonneg _) (by positivity)
        have h2 :
            (‖vwpContinuation (x * b) q n‖ *
                ‖Upstream.finiteQPoch (-x) q n‖) *
                ‖Upstream.finiteQPoch (-b) q n‖ ≤
              (((1 + RA) * Bv ^ n) * Bx ^ n) * Cb :=
          mul_le_mul h1 (hCb n) (norm_nonneg _) (by positivity)
        have h3 :
            ((‖vwpContinuation (x * b) q n‖ *
                ‖Upstream.finiteQPoch (-x) q n‖) *
                ‖Upstream.finiteQPoch (-b) q n‖) * ‖x‖ ^ n ≤
              ((((1 + RA) * Bv ^ n) * Bx ^ n) * Cb) * R ^ n :=
          mul_le_mul h2 hxpow (by positivity) (by positivity)
        calc
          _ = (((‖vwpContinuation (x * b) q n‖ *
                ‖Upstream.finiteQPoch (-x) q n‖) *
                ‖Upstream.finiteQPoch (-b) q n‖) * ‖x‖ ^ n) * ‖b‖ ^ n := by
              ring
          _ ≤ (((((1 + RA) * Bv ^ n) * Bx ^ n) * Cb) * R ^ n) *
                ‖b‖ ^ n :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (1 + RA) * Cb * K ^ n := by rw [← hexponential]; ring
      have htails :
          ‖denominatorTail x q n‖ * ‖denominatorTail b q n‖ ≤
            CaTail * CbTail :=
        mul_le_mul (hCaTail x hxR n) (hCbTail b (le_refl _) n)
          (norm_nonneg _) hCaTail0
      unfold clearedRightTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow]
      calc
        ‖vwpContinuation (x * b) q n‖ *
              ‖Upstream.finiteQPoch (-x) q n‖ *
              ‖Upstream.finiteQPoch (-b) q n‖ * 1 * ‖x‖ ^ n * ‖b‖ ^ n *
              ‖q‖ ^ sourceExponent n * ‖denominatorTail x q n‖ *
              ‖denominatorTail b q n‖ *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ =
            (‖vwpContinuation (x * b) q n‖ *
              ‖Upstream.finiteQPoch (-x) q n‖ *
              ‖Upstream.finiteQPoch (-b) q n‖ * ‖x‖ ^ n * ‖b‖ ^ n) *
            ‖q‖ ^ sourceExponent n *
            (‖denominatorTail x q n‖ * ‖denominatorTail b q n‖) *
            ‖(Upstream.finiteQPoch q q n)⁻¹‖ := by ring
        _ ≤ ((1 + RA) * Cb * K ^ n) * ‖q‖ ^ sourceExponent n *
            (CaTail * CbTail) * Cq := by
          exact mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_right hnum (by positivity)) htails
              (by positivity) (by positivity))
            (hCq n) (norm_nonneg _) (by positivity)
        _ = D * ‖thetaNatTerm z (q ^ 3) n‖ := by
          rw [← htheta]
          dsimp [D, z]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem clearedRightTerm_swap (a b q : ℂ) (n : ℕ) :
    clearedRightTerm a b q n = clearedRightTerm b a q n := by
  unfold clearedRightTerm
  ring

theorem clearedRightSeries_swap (a b q : ℂ) :
    clearedRightSeries a b q = clearedRightSeries b a q := by
  exact tsum_congr (clearedRightTerm_swap a b q)

theorem continuous_clearedRightSeries_secondParameter
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun b : ℂ => clearedRightSeries a b q) := by
  convert continuous_clearedRightSeries_parameter a q hq using 1 <;> (try with_reducible rfl)
  funext b
  exact clearedRightSeries_swap a b q

/-! ## Countable removal of the Watson-only exceptional parameters -/

/-- For fixed `b,q`, these are exactly the first-parameter values excluded by
the fields of `Watson.StaticRegular`: zero, the removable head `-1`, the
removable value `a*b=1`, and the two finite-product zero families. -/
def watsonExceptionalFirst (b q : ℂ) : Set ℂ :=
  ({0, -1, b⁻¹} : Set ℂ) ∪
    Set.range (fun m : ℕ => -(q ^ (m + 1))⁻¹) ∪
    Set.range (fun m : ℕ => (b * q ^ (m + 1))⁻¹)

theorem watsonExceptionalFirst_countable (b q : ℂ) :
    (watsonExceptionalFirst b q).Countable := by
  unfold watsonExceptionalFirst
  exact (((((Set.countable_singleton (b⁻¹)).insert (-1)).insert 0).union
    (Set.countable_range fun m : ℕ => -(q ^ (m + 1))⁻¹)).union
    (Set.countable_range fun m : ℕ => (b * q ^ (m + 1))⁻¹))

theorem watsonRegularFirst_dense (b q : ℂ) :
    Dense (watsonExceptionalFirst b q)ᶜ :=
  (watsonExceptionalFirst_countable b q).dense_compl ℂ

/-- The unshifted family `(-x;q)_n` differs from the genuine denominator
family only by the removable head factor `1+x`. -/
theorem finiteQPoch_neg_ne_zero_of_shifted
    (x q : ℂ) (hhead : 1 + x ≠ 0)
    (hshift : ∀ n : ℕ, Upstream.finiteQPoch (-x * q) q n ≠ 0) :
    ∀ n : ℕ, Upstream.finiteQPoch (-x) q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n =>
      have hidentity :
          Upstream.finiteQPoch (-x) q (n + 1) =
            (1 + x) * Upstream.finiteQPoch (-x * q) q n := by
        rw [Upstream.finiteQPoch_succ]
        simpa [mul_assoc, mul_comm] using
          (finiteQPoch_parameter_shift (-x) q n).symm
      rw [hidentity]
      exact mul_ne_zero hhead (hshift n)

/-- Outside the first exceptional set, all fields of the finite Watson
regularity structure hold.  The hypotheses on `b` are precisely those left
fixed during this first density pass. -/
theorem staticRegular_of_not_mem_watsonExceptionalFirst
    (a b q : ℂ) (hq0 : q ≠ 0) (hb0 : b ≠ 0) (hbHead : 1 + b ≠ 0)
    (hbShift : ∀ n : ℕ, Upstream.finiteQPoch (-b * q) q n ≠ 0)
    (ha : a ∉ watsonExceptionalFirst b q) :
    Watson.StaticRegular a b q := by
  have ha0 : a ≠ 0 := by
    intro h
    apply ha
    simp [watsonExceptionalFirst, h]
  have haHead : 1 + a ≠ 0 := by
    intro h
    have haNeg : a = -1 := eq_neg_of_add_eq_zero_right h
    apply ha
    simp [watsonExceptionalFirst, haNeg]
  have hab1 : 1 - a * b ≠ 0 := by
    intro h
    have hprod : a * b = 1 := (sub_eq_zero.mp h).symm
    have hvalue : a = b⁻¹ := by
      field_simp [hb0]
      exact hprod
    apply ha
    simp [watsonExceptionalFirst, hvalue]
  have haShift : ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q) q n ≠ 0 := by
    apply finiteQPoch_ne_zero_of_factors
    intro m
    change 1 - (-a * q) * q ^ m ≠ 0
    intro h
    have hmul : a * q ^ (m + 1) = -1 := by
      have := (sub_eq_zero.mp h).symm
      calc
        a * q ^ (m + 1) = a * q * q ^ m := by rw [pow_succ']; ring
        _ = -((-a * q) * q ^ m) := by ring
        _ = -1 := by rw [this]
    have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    have hvalue : a = -(q ^ (m + 1))⁻¹ := by
      field_simp [hqpow]
      exact hmul
    apply ha
    simp only [watsonExceptionalFirst, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact Or.inl (Or.inr ⟨m, hvalue.symm⟩)
  have habq : ∀ n : ℕ,
      Upstream.finiteQPoch (a * b * q) q n ≠ 0 := by
    apply finiteQPoch_ne_zero_of_factors
    intro m
    change 1 - (a * b * q) * q ^ m ≠ 0
    intro h
    have hmul : a * (b * q ^ (m + 1)) = 1 := by
      rw [pow_succ']
      simpa [mul_assoc] using (sub_eq_zero.mp h).symm
    have hden : b * q ^ (m + 1) ≠ 0 :=
      mul_ne_zero hb0 (pow_ne_zero _ hq0)
    have hvalue : a = (b * q ^ (m + 1))⁻¹ := by
      field_simp [hden]
      simpa [mul_assoc] using hmul
    apply ha
    simp only [watsonExceptionalFirst, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact Or.inr ⟨m, hvalue.symm⟩
  exact ⟨ha0, hb0, hab1, habq,
    finiteQPoch_neg_ne_zero_of_shifted a q haHead haShift,
    finiteQPoch_neg_ne_zero_of_shifted b q hbHead hbShift,
    haShift, hbShift⟩

/-- The second density pass varies the parameter held fixed above.  Only its
zero, removable head, and genuine denominator poles remain exceptional. -/
def watsonExceptionalSecond (q : ℂ) : Set ℂ :=
  ({0, -1} : Set ℂ) ∪
    Set.range (fun m : ℕ => -(q ^ (m + 1))⁻¹)

theorem watsonExceptionalSecond_countable (q : ℂ) :
    (watsonExceptionalSecond q).Countable := by
  unfold watsonExceptionalSecond
  exact (((Set.countable_singleton (-1 : ℂ)).insert 0).union
    (Set.countable_range fun m : ℕ => -(q ^ (m + 1))⁻¹))

theorem watsonRegularSecond_dense (q : ℂ) :
    Dense (watsonExceptionalSecond q)ᶜ :=
  (watsonExceptionalSecond_countable q).dense_compl ℂ

theorem secondParameter_regular_of_not_mem
    (b q : ℂ) (hq0 : q ≠ 0) (hb : b ∉ watsonExceptionalSecond q) :
    b ≠ 0 ∧ 1 + b ≠ 0 ∧
      ∀ n : ℕ, Upstream.finiteQPoch (-b * q) q n ≠ 0 := by
  have hb0 : b ≠ 0 := by
    intro h
    apply hb
    simp [watsonExceptionalSecond, h]
  have hbHead : 1 + b ≠ 0 := by
    intro h
    have hbNeg : b = -1 := eq_neg_of_add_eq_zero_right h
    apply hb
    simp [watsonExceptionalSecond, hbNeg]
  refine ⟨hb0, hbHead, ?_⟩
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (-b * q) * q ^ m ≠ 0
  intro h
  have hmul : b * q ^ (m + 1) = -1 := by
    have := (sub_eq_zero.mp h).symm
    calc
      b * q ^ (m + 1) = b * q * q ^ m := by rw [pow_succ']; ring
      _ = -((-b * q) * q ^ m) := by ring
      _ = -1 := by rw [this]
  have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hvalue : b = -(q ^ (m + 1))⁻¹ := by
    field_simp [hqpow]
    exact hmul
  apply hb
  simp only [watsonExceptionalSecond, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact Or.inr ⟨m, hvalue.symm⟩

/-! ## Two density passes and the corrected theorem -/

/-- With the second parameter Watson-regular, density in the first parameter
removes every remaining Watson-only exclusion from the cleared identity. -/
theorem clearedStatement_of_secondParameter_regular
    (b q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hb0 : b ≠ 0) (hbHead : 1 + b ≠ 0)
    (hbShift : ∀ n : ℕ, Upstream.finiteQPoch (-b * q) q n ≠ 0) :
    ∀ a : ℂ, clearedStatement a b q := by
  let f : ℂ → ℂ := fun a =>
    qPochhammerInfinity (a * b * q) q * clearedLeftSeries a b q
  let g : ℂ → ℂ := fun a => clearedRightSeries a b q
  have hprefactor : Continuous
      (fun a : ℂ => qPochhammerInfinity (a * b * q) q) := by
    have h := Entry_4_2_1.continuous_aqPochhammerInfinity q hq
    have hin : Continuous (fun a : ℂ => a * b) :=
      continuous_id.mul continuous_const
    have hcomp := h.comp hin
    simpa [Function.comp_def, mul_assoc] using hcomp
  have hf : Continuous f :=
    hprefactor.mul (continuous_clearedLeftSeries_parameter b q hq)
  have hg : Continuous g := continuous_clearedRightSeries_parameter b q hq
  have hd := (watsonRegularFirst_dense b q).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext a
    have hreg := staticRegular_of_not_mem_watsonExceptionalFirst
      a b q hq0 hb0 hbHead hbShift a.property
    have hwatson : watsonDomain a b q := ⟨hq, hreg⟩
    have hcorrected := identity_of_watsonDomain a b q hwatson
    exact (correctedStatement_iff_clearedStatement a b q
      (watsonDomain_subset_literalDomain hwatson).1).mp hcorrected
  intro a
  exact congrFun heq a

/-- A second density pass removes the restrictions on the parameter held
fixed above, including the removable endpoints `b=0` and `b=-1`. -/
theorem clearedStatement_of_q_ne_zero
    (a b q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    clearedStatement a b q := by
  let f : ℂ → ℂ := fun b =>
    qPochhammerInfinity (a * b * q) q * clearedLeftSeries a b q
  let g : ℂ → ℂ := fun b => clearedRightSeries a b q
  have hprefactor : Continuous
      (fun b : ℂ => qPochhammerInfinity (a * b * q) q) := by
    have h := Entry_4_2_1.continuous_aqPochhammerInfinity q hq
    have hin : Continuous (fun b : ℂ => a * b) :=
      continuous_const.mul continuous_id
    have hcomp := h.comp hin
    simpa [Function.comp_def, mul_assoc] using hcomp
  have hf : Continuous f :=
    hprefactor.mul (continuous_clearedLeftSeries_secondParameter a q hq)
  have hg : Continuous g :=
    continuous_clearedRightSeries_secondParameter a q hq
  have hd := (watsonRegularSecond_dense q).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext b
    obtain ⟨hb0, hbHead, hbShift⟩ :=
      secondParameter_regular_of_not_mem b q hq0 b.property
    exact clearedStatement_of_secondParameter_regular
      b q hq hq0 hb0 hbHead hbShift a
  exact congrFun heq b

theorem correctedDomain_zero (a b : ℂ) : correctedDomain a b 0 := by
  refine ⟨by norm_num [printedDomain], ?_, ?_⟩
  · intro n
    simp only [mul_zero]
    rw [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
    exact one_ne_zero
  · intro n
    simp only [mul_zero]
    rw [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
    exact one_ne_zero

theorem clearedStatement_zero (a b : ℂ) : clearedStatement a b 0 := by
  exact (correctedStatement_iff_clearedStatement a b 0
    (correctedDomain_zero a b)).mp (correctedStatement_zero a b)

/-- Entry 4.2.16 on the genuine denominator-regular source domain.  The
proof uses Watson only on a dense auxiliary locus and removes every
proof-route exclusion through the denominator-cleared continuous identity. -/
theorem identity
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    correctedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedStatement_zero a b
  · exact (correctedStatement_iff_clearedStatement a b q hdom).mpr
      (clearedStatement_of_q_ne_zero a b q hdom.1 hq0)

/-- Entry 4.2.16 with the printed quotient notation on its full regular
locus.  The corrected-domain theorem supplies the removable extension, while
`relationToSource` restores the literal negative-index presentation exactly
where all of its extra factors are nonzero. -/
theorem literalIdentity
    (a b q : ℂ) (hdom : literalDomain a b q) :
    literalStatement a b q :=
  (relationToSource a b q hdom).mp
    (identity a b q (literalDomain_subset_correctedDomain hdom))

end RNotes.PartII.Chapter04.Entry_4_2_16


