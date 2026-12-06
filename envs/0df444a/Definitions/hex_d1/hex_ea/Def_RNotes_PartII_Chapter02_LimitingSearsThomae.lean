-- Prove2me | Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae
-- name    : RNotes_PartII_Chapter02_LimitingSearsThomae
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:20:45.878396+00:00
-- url     : https://prove2.me/theorems/d1ea813c-a4c4-5bf5-b9fa-8300d6ad3174
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.LimitingSearsThomae
-- statement:
--   Support module `RNotes.PartII.Chapter02.LimitingSearsThomae` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 47 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.LimitingSearsThomae of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_09.Def_RNotes_PartII_Chapter02_SearsThomae
import Definitions.hex_f7.hex_26.Def_RNotes_PartII_Chapter01_Entry_1_7_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The limiting Sears--Thomae transformation

Equation (2.1.3) is obtained in the book by writing `C → ∞` in the
Sears--Thomae transformation (2.1.1).  This file makes that instruction
literal.  We put `t = Q^N`, replace `C` by `1/t`, and combine the apparently
unbounded finite product with the vanishing series argument before taking a
limit:

```text
  (1/t;Q)_n t^n = product_{k<n} (t-Q^k)
      → (-1)^n Q^(n choose 2).
```

The product on the right is the finite algebraic mechanism hidden by the
notation `C → ∞`.  Its values along `t=Q^N` have a uniform quadratic-theta
majorant, so dominated convergence justifies the limit of the first series.
The transformed series has a geometric argument and uses the bounded-product
majorant developed in Chapter 1.  Thus the limiting transformation is proved
from the already verified Sears identity without assigning a value at an
infinite parameter.
-/

namespace RNotes.PartII.Chapter02.LimitingSearsThomae

open RNotes
open SearsThomae
open Filter
open scoped Topology

/-! ## The finite polynomial behind `C → ∞` -/

/-- The homogeneous finite product obtained after multiplying
`(1/t;Q)_n` by `t^n`.  Unlike the quotient presentation, it remains defined
at `t=0`. -/
noncomputable def inverseParameterDeformation
    (Q t : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (t - Q ^ k)

@[simp] theorem inverseParameterDeformation_zero (Q t : ℂ) :
    inverseParameterDeformation Q t 0 = 1 := by
  simp [inverseParameterDeformation]

/-- Adding one factor exposes the recurrence used in both the algebraic
identification and the quadratic majorant. -/
theorem inverseParameterDeformation_succ (Q t : ℂ) (n : ℕ) :
    inverseParameterDeformation Q t (n + 1) =
      inverseParameterDeformation Q t n * (t - Q ^ n) := by
  simp [inverseParameterDeformation, Finset.prod_range_succ]

/-! The first three values are semantic regression checks for the sign and
backward-triangular exponent.  In particular, the endpoint at `t=0` is
`-Q^3` in length three, excluding the forward-triangular exponent. -/

@[simp] theorem inverseParameterDeformation_one (Q t : ℂ) :
    inverseParameterDeformation Q t 1 = t - 1 := by
  simp [inverseParameterDeformation_succ]

@[simp] theorem inverseParameterDeformation_two (Q t : ℂ) :
    inverseParameterDeformation Q t 2 = (t - 1) * (t - Q) := by
  simp [inverseParameterDeformation_succ]

@[simp] theorem inverseParameterDeformation_three (Q t : ℂ) :
    inverseParameterDeformation Q t 3 =
      (t - 1) * (t - Q) * (t - Q ^ 2) := by
  simp [inverseParameterDeformation_succ]

/-- For nonzero `t`, the polynomial deformation is exactly the scaled
finite q-Pochhammer with the reciprocal parameter. -/
theorem finitePoch_inv_mul_pow_eq_deformation
    (Q t : ℂ) (ht : t ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (1 / t) Q n * t ^ n =
      inverseParameterDeformation Q t n := by
  induction n with
  | zero => simp [inverseParameterDeformation]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, pow_succ,
        inverseParameterDeformation_succ, ← ih]
      field_simp [ht]

/-- At the limiting parameter `t=0`, the deformation becomes the signed
backward-triangular power occurring in (2.1.3). -/
theorem inverseParameterDeformation_at_zero (Q : ℂ) (n : ℕ) :
    inverseParameterDeformation Q 0 n =
      (-1) ^ n * Q ^ Nat.choose n 2 := by
  induction n with
  | zero => simp [inverseParameterDeformation]
  | succ n ih =>
      rw [inverseParameterDeformation_succ, ih, RNotes.choose_two_succ,
        pow_add, pow_succ]
      simp
      ring

/-- For each fixed length, the scaled reciprocal product converges to its
signed triangular endpoint along `t=Q^N`. -/
theorem tendsto_inverseParameterDeformation_qpow
    (Q : ℂ) (hQ : BaseDomain Q) (n : ℕ) :
    Tendsto (fun N : ℕ => inverseParameterDeformation Q (Q ^ N) n)
      atTop (𝓝 ((-1) ^ n * Q ^ Nat.choose n 2)) := by
  have hpow : Tendsto (fun N : ℕ => Q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hcontinuous :
      Tendsto (fun t : ℂ => inverseParameterDeformation Q t n)
        (𝓝 0) (𝓝 (inverseParameterDeformation Q 0 n)) := by
    unfold inverseParameterDeformation
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    exact tendsto_id.sub tendsto_const_nhds
  first | exact hcontinuous.comp hpow | (have hsimpa_aux := hcontinuous.comp hpow; simp [inverseParameterDeformation_at_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hcontinuous.comp hpow; simp [inverseParameterDeformation_at_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta inverseParameterDeformation_at_zero; simpa [inverseParameterDeformation_at_zero] using hcontinuous.comp hpow) | simpa [inverseParameterDeformation_at_zero] using hcontinuous.comp hpow

/-- Before the truncation index, every factor is bounded by twice the
corresponding q-power.  Their product is the unilateral theta majorant
`thetaNatTerm 2 Q n`. -/
theorem norm_inverseParameterDeformation_qpow_le
    (Q : ℂ) (hQ : BaseDomain Q) (N n : ℕ) (hn : n ≤ N) :
    ‖inverseParameterDeformation Q (Q ^ N) n‖ ≤
      ‖thetaNatTerm 2 Q n‖ := by
  induction n with
  | zero => simp [inverseParameterDeformation, thetaNatTerm]
  | succ n ih =>
      have hnN : n ≤ N := le_trans (Nat.le_succ n) hn
      have hpow : ‖Q‖ ^ N ≤ ‖Q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg Q) hQ.le hnN
      have hsub : ‖Q ^ N - Q ^ n‖ ≤ 2 * ‖Q‖ ^ n := by
        calc
          ‖Q ^ N - Q ^ n‖ ≤ ‖Q ^ N‖ + ‖Q ^ n‖ := norm_sub_le _ _
          _ = ‖Q‖ ^ N + ‖Q‖ ^ n := by rw [norm_pow, norm_pow]
          _ ≤ ‖Q‖ ^ n + ‖Q‖ ^ n := add_le_add hpow le_rfl
          _ = 2 * ‖Q‖ ^ n := by ring
      rw [inverseParameterDeformation_succ, thetaNatTerm_succ,
        norm_mul, norm_mul]
      have hfactor : ‖Q ^ N - Q ^ n‖ ≤ ‖(2 : ℂ) * Q ^ n‖ := by
        simpa [norm_mul, norm_pow] using hsub
      simpa [mul_comm] using
        mul_le_mul (ih hnN) hfactor (norm_nonneg _) (norm_nonneg _)

/-- Above the truncation index, the factor with exponent `N` makes the
deformation vanish. -/
theorem inverseParameterDeformation_qpow_eq_zero
    (Q : ℂ) (N n : ℕ) (hN : N < n) :
    inverseParameterDeformation Q (Q ^ N) n = 0 := by
  rw [inverseParameterDeformation]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hN)
  simp

/-! ## The two limiting series -/

/-- The coefficient in the limiting left series before the signed quadratic
power and the two lower product tails are attached. -/
noncomputable def limitingLeftCoefficient
    (A B Q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch A Q n *
      RNotes.Upstream.finiteQPoch B Q n /
    RNotes.Upstream.finiteQPoch Q Q n

/-- The denominator-free left summand in the limiting Sears--Thomae
transformation.  The lower parameters `D,E` are represented by their shifted
infinite tails. -/
noncomputable def limitingLeftTailTerm
    (A B D E Q : ℂ) (n : ℕ) : ℂ :=
  limitingLeftCoefficient A B Q n *
      ((-1) ^ n * (D * E / (A * B)) ^ n * Q ^ Nat.choose n 2) *
    qPochhammerInfinity (D * Q ^ n) Q *
    qPochhammerInfinity (E * Q ^ n) Q

/-- The denominator-free limiting left series. -/
noncomputable def limitingLeftTail
    (A B D E Q : ℂ) : ℂ :=
  ∑' n : ℕ, limitingLeftTailTerm A B D E Q n

/-- The coefficient in the transformed limiting series, before its geometric
power and single lower product tail are attached. -/
noncomputable def limitingRightCoefficient
    (A B D Q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch A Q n *
      RNotes.Upstream.finiteQPoch (D / B) Q n /
    RNotes.Upstream.finiteQPoch Q Q n

/-- The denominator-free transformed summand in (2.1.3). -/
noncomputable def limitingRightTailTerm
    (A B D E Q : ℂ) (n : ℕ) : ℂ :=
  limitingRightCoefficient A B D Q n * (E / A) ^ n *
    qPochhammerInfinity (D * Q ^ n) Q

/-- The denominator-free transformed series in (2.1.3). -/
noncomputable def limitingRightTail
    (A B D E Q : ℂ) : ℂ :=
  ∑' n : ℕ, limitingRightTailTerm A B D E Q n

/-- The ordinary left summand printed in (2.1.3). -/
noncomputable def limitingLeftTerm
    (A B D E Q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * RNotes.Upstream.finiteQPoch A Q n *
      RNotes.Upstream.finiteQPoch B Q n /
    (RNotes.Upstream.finiteQPoch Q Q n *
      RNotes.Upstream.finiteQPoch D Q n *
      RNotes.Upstream.finiteQPoch E Q n) *
    (D * E / (A * B)) ^ n * Q ^ Nat.choose n 2

/-- The ordinary left series printed in (2.1.3). -/
noncomputable def limitingLeft
    (A B D E Q : ℂ) : ℂ :=
  ∑' n : ℕ, limitingLeftTerm A B D E Q n

/-- The ordinary transformed summand printed in (2.1.3). -/
noncomputable def limitingRightTerm
    (A B D E Q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch A Q n *
      RNotes.Upstream.finiteQPoch (D / B) Q n /
    (RNotes.Upstream.finiteQPoch Q Q n *
      RNotes.Upstream.finiteQPoch D Q n) * (E / A) ^ n

/-- The ordinary transformed series printed in (2.1.3). -/
noncomputable def limitingRight
    (A B D E Q : ℂ) : ℂ :=
  ∑' n : ℕ, limitingRightTerm A B D E Q n

/-! ## Absolute convergence and product-tail bridges -/

/-- The nonquadratic factors of the limiting left tail have one uniform norm
bound.  Each factor sequence converges: two finite q-Pochhammers approach
their infinite products, and both shifted tails approach one. -/
theorem exists_limitingLeftTail_norm_bound
    (A B D E Q : ℂ) (hQ : BaseDomain Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖limitingLeftCoefficient A B Q n‖ *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity (E * Q ^ n) Q‖ ≤ C := by
  have hcoefficient :
      Tendsto (limitingLeftCoefficient A B Q) atTop
        (𝓝 ((qPochhammerInfinity A Q * qPochhammerInfinity B Q) /
          qPochhammerInfinity Q Q)) := by
    exact
      ((tendsto_finiteQPoch_atTop A Q hQ).mul
        (tendsto_finiteQPoch_atTop B Q hQ)).div
        (tendsto_finiteQPoch_atTop Q Q hQ)
        (eulerPochhammerInfinity_ne_zero Q hQ)
  have hD :
      Tendsto (fun n : ℕ => qPochhammerInfinity (D * Q ^ n) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow D Q hQ
  have hE :
      Tendsto (fun n : ℕ => qPochhammerInfinity (E * Q ^ n) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow E Q hQ
  obtain ⟨C₁, hC₁⟩ :=
    (Metric.isBounded_range_of_tendsto _ hcoefficient).exists_norm_le
  obtain ⟨C₂, hC₂⟩ :=
    (Metric.isBounded_range_of_tendsto _ hD).exists_norm_le
  obtain ⟨C₃, hC₃⟩ :=
    (Metric.isBounded_range_of_tendsto _ hE).exists_norm_le
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (limitingLeftCoefficient A B Q 0)).trans
      (hC₁ _ ⟨0, rfl⟩)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (qPochhammerInfinity D Q)).trans
      (hC₂ _ ⟨0, by simp⟩)
  have hC₃0 : 0 ≤ C₃ :=
    (norm_nonneg (qPochhammerInfinity E Q)).trans
      (hC₃ _ ⟨0, by simp⟩)
  refine ⟨C₁ * C₂ * C₃, mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0,
    fun n => ?_⟩
  gcongr
  · exact hC₁ _ ⟨n, rfl⟩
  · exact hC₂ _ ⟨n, rfl⟩
  · exact hC₃ _ ⟨n, rfl⟩

/-- The quadratic q-power makes the limiting left tail absolutely summable
for arbitrary nonzero upper parameters. -/
theorem limitingLeftTail_summable
    (A B D E Q : ℂ) (hQ : BaseDomain Q) :
    Summable (limitingLeftTailTerm A B D E Q) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_limitingLeftTail_norm_bound A B D E Q hQ
  let K : ℂ := D * E / (A * B)
  have hmajor : Summable (fun n : ℕ => C * ‖thetaNatTerm K Q n‖) :=
    (summable_thetaNatTerm K Q hQ).norm.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [limitingLeftTailTerm, norm_mul, norm_mul, norm_mul]
  have htheta :
      ‖(-1 : ℂ) ^ n * K ^ n * Q ^ Nat.choose n 2‖ =
        ‖thetaNatTerm K Q n‖ := by
    simp [thetaNatTerm, norm_pow]
  rw [show D * E / (A * B) = K by rfl, htheta]
  calc
    ‖limitingLeftCoefficient A B Q n‖ * ‖thetaNatTerm K Q n‖ *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity (E * Q ^ n) Q‖ =
        (‖limitingLeftCoefficient A B Q n‖ *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity (E * Q ^ n) Q‖) *
          ‖thetaNatTerm K Q n‖ := by ring
    _ ≤ C * ‖thetaNatTerm K Q n‖ :=
      mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)

/-- The fixed coefficient and the remaining lower tail in the transformed
series have a uniform norm bound. -/
theorem exists_limitingRightTail_norm_bound
    (A B D Q : ℂ) (hQ : BaseDomain Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖limitingRightCoefficient A B D Q n‖ *
        ‖qPochhammerInfinity (D * Q ^ n) Q‖ ≤ C := by
  have hcoefficient :
      Tendsto (limitingRightCoefficient A B D Q) atTop
        (𝓝 ((qPochhammerInfinity A Q *
            qPochhammerInfinity (D / B) Q) /
          qPochhammerInfinity Q Q)) := by
    exact
      ((tendsto_finiteQPoch_atTop A Q hQ).mul
        (tendsto_finiteQPoch_atTop (D / B) Q hQ)).div
        (tendsto_finiteQPoch_atTop Q Q hQ)
        (eulerPochhammerInfinity_ne_zero Q hQ)
  have hD :
      Tendsto (fun n : ℕ => qPochhammerInfinity (D * Q ^ n) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow D Q hQ
  obtain ⟨C₁, hC₁⟩ :=
    (Metric.isBounded_range_of_tendsto _ hcoefficient).exists_norm_le
  obtain ⟨C₂, hC₂⟩ :=
    (Metric.isBounded_range_of_tendsto _ hD).exists_norm_le
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (limitingRightCoefficient A B D Q 0)).trans
      (hC₁ _ ⟨0, rfl⟩)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (qPochhammerInfinity D Q)).trans
      (hC₂ _ ⟨0, by simp⟩)
  refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun n => ?_⟩
  exact mul_le_mul (hC₁ _ ⟨n, rfl⟩) (hC₂ _ ⟨n, rfl⟩)
    (norm_nonneg _) hC₁0

/-- The transformed limiting series is geometric after its bounded
q-Pochhammer coefficient is removed. -/
theorem limitingRightTail_summable
    (A B D E Q : ℂ) (hQ : BaseDomain Q) (hEA : ‖E / A‖ < 1) :
    Summable (limitingRightTailTerm A B D E Q) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_limitingRightTail_norm_bound A B D Q hQ
  have hmajor : Summable (fun n : ℕ => C * ‖E / A‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hEA).mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [limitingRightTailTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖limitingRightCoefficient A B D Q n‖ * ‖E / A‖ ^ n *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ =
        (‖limitingRightCoefficient A B D Q n‖ *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖) * ‖E / A‖ ^ n := by ring
    _ ≤ C * ‖E / A‖ ^ n :=
      mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg _) n)

/-- On the regular locus of `D,E`, the two lower product tails join their
finite prefixes.  Thus the tail series is exactly the ordinary left series
multiplied by `(D;Q)_∞(E;Q)_∞`. -/
theorem limitingLeftTail_eq_products_mul
    (A B D E Q : ℂ) (hQ : BaseDomain Q)
    (hD : DenominatorAdmissible D Q)
    (hE : DenominatorAdmissible E Q) :
    limitingLeftTail A B D E Q =
      qPochhammerInfinity D Q * qPochhammerInfinity E Q *
        limitingLeft A B D E Q := by
  rw [limitingLeftTail, limitingLeft, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hDsplit := qPochhammerInfinity_eq_finite_mul_shift D Q hQ n
  have hEsplit := qPochhammerInfinity_eq_finite_mul_shift E Q hQ n
  have hEuler := finiteEulerPochhammer_ne_zero Q hQ n
  rw [limitingLeftTailTerm, limitingLeftCoefficient, limitingLeftTerm,
    hDsplit, hEsplit]
  field_simp [hEuler, hD n, hE n]

/-- On the regular locus of `D`, the remaining lower tail similarly converts
the transformed tail series to the ordinary right series. -/
theorem limitingRightTail_eq_product_mul
    (A B D E Q : ℂ) (hQ : BaseDomain Q)
    (hD : DenominatorAdmissible D Q) :
    limitingRightTail A B D E Q =
      qPochhammerInfinity D Q * limitingRight A B D E Q := by
  rw [limitingRightTail, limitingRight, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hDsplit := qPochhammerInfinity_eq_finite_mul_shift D Q hQ n
  have hEuler := finiteEulerPochhammer_ne_zero Q hQ n
  rw [limitingRightTailTerm, limitingRightCoefficient, limitingRightTerm,
    hDsplit]
  field_simp [hEuler, hD n]

/-! ## Dominated limit of the original Sears series -/

/-- The first Sears tail after `C=1/Q^N` and
`z=(D*E/(A*B))*Q^N`, with the reciprocal parameter already homogenized. -/
noncomputable def deformedLimitingLeftTailTerm
    (A B D E Q : ℂ) (N n : ℕ) : ℂ :=
  limitingLeftCoefficient A B Q n *
      (D * E / (A * B)) ^ n *
      inverseParameterDeformation Q (Q ^ N) n *
    qPochhammerInfinity (D * Q ^ n) Q *
    qPochhammerInfinity (E * Q ^ n) Q

/-- The homogenized first Sears tail along the reciprocal q-power orbit. -/
noncomputable def deformedLimitingLeftTail
    (A B D E Q : ℂ) (N : ℕ) : ℂ :=
  ∑' n : ℕ, deformedLimitingLeftTailTerm A B D E Q N n

/-- The finite reciprocal parameter and the vanishing argument combine
exactly into `inverseParameterDeformation`; this is the algebraic step that
must precede every analytic limit. -/
theorem threePhiTwoTail_inverseParameter_eq_deformedTerm
    (A B D E Q : ℂ) (hQ0 : Q ≠ 0) (N n : ℕ) :
    threePhiTwoTailTerm A B (1 / Q ^ N) D E Q
        ((D * E / (A * B)) * Q ^ N) n =
      deformedLimitingLeftTailTerm A B D E Q N n := by
  have ht : Q ^ N ≠ 0 := pow_ne_zero N hQ0
  have hdeformation := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) ht n
  have hscaled :
      RNotes.Upstream.finiteQPoch (1 / Q ^ N) Q n *
          ((D * E / (A * B)) * Q ^ N) ^ n =
        (D * E / (A * B)) ^ n *
          inverseParameterDeformation Q (Q ^ N) n := by
    rw [mul_pow]
    calc
      RNotes.Upstream.finiteQPoch (1 / Q ^ N) Q n *
          ((D * E / (A * B)) ^ n * (Q ^ N) ^ n) =
        (D * E / (A * B)) ^ n *
          (RNotes.Upstream.finiteQPoch (1 / Q ^ N) Q n *
            (Q ^ N) ^ n) := by ring
      _ = (D * E / (A * B)) ^ n *
          inverseParameterDeformation Q (Q ^ N) n := by rw [hdeformation]
  rw [threePhiTwoTailTerm, deformedLimitingLeftTailTerm,
    limitingLeftCoefficient]
  rw [show
      RNotes.Upstream.finiteQPoch A Q n *
            RNotes.Upstream.finiteQPoch B Q n *
            RNotes.Upstream.finiteQPoch (1 / Q ^ N) Q n /
          RNotes.Upstream.finiteQPoch Q Q n *
            ((D * E / (A * B)) * Q ^ N) ^ n =
        limitingLeftCoefficient A B Q n *
          (RNotes.Upstream.finiteQPoch (1 / Q ^ N) Q n *
            ((D * E / (A * B)) * Q ^ N) ^ n) by
      rw [limitingLeftCoefficient]
      ring]
  rw [hscaled]
  simp only [limitingLeftCoefficient]
  ring_nf

/-- The complete product-tail series at reciprocal parameter `1/Q^N` is the
homogenized deformation above. -/
theorem threePhiTwoTail_inverseParameter_eq_deformed
    (A B D E Q : ℂ) (hQ0 : Q ≠ 0) (N : ℕ) :
    threePhiTwoTail A B (1 / Q ^ N) D E Q
        ((D * E / (A * B)) * Q ^ N) =
      deformedLimitingLeftTail A B D E Q N := by
  rw [threePhiTwoTail, deformedLimitingLeftTail]
  apply tsum_congr
  exact threePhiTwoTail_inverseParameter_eq_deformedTerm A B D E Q hQ0 N

/-- Each fixed deformed left summand converges to the signed quadratic
summand of (2.1.3). -/
theorem tendsto_deformedLimitingLeftTailTerm
    (A B D E Q : ℂ) (hQ : BaseDomain Q) (n : ℕ) :
    Tendsto (fun N : ℕ => deformedLimitingLeftTailTerm A B D E Q N n)
      atTop (𝓝 (limitingLeftTailTerm A B D E Q n)) := by
  have hdeform := tendsto_inverseParameterDeformation_qpow Q hQ n
  have hconst :
      Tendsto
        (fun _ : ℕ =>
          limitingLeftCoefficient A B Q n *
            (D * E / (A * B)) ^ n)
        atTop
        (𝓝 (limitingLeftCoefficient A B Q n *
          (D * E / (A * B)) ^ n)) :=
    tendsto_const_nhds
  have ht :=
    (((hconst.mul hdeform).mul_const
      (qPochhammerInfinity (D * Q ^ n) Q)).mul_const
      (qPochhammerInfinity (E * Q ^ n) Q))
  simpa [deformedLimitingLeftTailTerm, limitingLeftTailTerm, mul_assoc,
    mul_left_comm, mul_comm] using ht

/-- Every member of the reciprocal-parameter family is dominated by the
same quadratic theta series. -/
theorem norm_deformedLimitingLeftTailTerm_le
    (A B D E Q : ℂ) (hQ : BaseDomain Q) (C : ℝ)
    (hC0 : 0 ≤ C)
    (hC : ∀ n : ℕ,
      ‖limitingLeftCoefficient A B Q n‖ *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity (E * Q ^ n) Q‖ ≤ C)
    (N n : ℕ) :
    ‖deformedLimitingLeftTailTerm A B D E Q N n‖ ≤
      C * ‖thetaNatTerm (2 * (D * E / (A * B))) Q n‖ := by
  by_cases hn : n ≤ N
  · have hdeform := norm_inverseParameterDeformation_qpow_le Q hQ N n hn
    have htheta :
        ‖(D * E / (A * B)) ^ n‖ * ‖thetaNatTerm 2 Q n‖ =
          ‖thetaNatTerm (2 * (D * E / (A * B))) Q n‖ := by
      simp [thetaNatTerm, norm_pow]
      ring
    rw [deformedLimitingLeftTailTerm, norm_mul, norm_mul, norm_mul, norm_mul]
    calc
      ‖limitingLeftCoefficient A B Q n‖ *
            ‖(D * E / (A * B)) ^ n‖ *
            ‖inverseParameterDeformation Q (Q ^ N) n‖ *
            ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
            ‖qPochhammerInfinity (E * Q ^ n) Q‖ ≤
          (‖limitingLeftCoefficient A B Q n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
              ‖qPochhammerInfinity (E * Q ^ n) Q‖) *
            (‖(D * E / (A * B)) ^ n‖ * ‖thetaNatTerm 2 Q n‖) := by
        calc
          _ = (‖limitingLeftCoefficient A B Q n‖ *
                  ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
                  ‖qPochhammerInfinity (E * Q ^ n) Q‖) *
                (‖(D * E / (A * B)) ^ n‖ *
                  ‖inverseParameterDeformation Q (Q ^ N) n‖) := by ring
          _ ≤ (‖limitingLeftCoefficient A B Q n‖ *
                  ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
                  ‖qPochhammerInfinity (E * Q ^ n) Q‖) *
                (‖(D * E / (A * B)) ^ n‖ * ‖thetaNatTerm 2 Q n‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdeform (norm_nonneg _))
              (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (norm_nonneg _))
      _ ≤ C *
          (‖(D * E / (A * B)) ^ n‖ * ‖thetaNatTerm 2 Q n‖) :=
        mul_le_mul_of_nonneg_right (hC n)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * ‖thetaNatTerm (2 * (D * E / (A * B))) Q n‖ := by
        rw [htheta]
  · have hzero := inverseParameterDeformation_qpow_eq_zero Q N n
      (Nat.lt_of_not_ge hn)
    simp [deformedLimitingLeftTailTerm, hzero,
      mul_nonneg hC0 (norm_nonneg _)]

/-- Dominated convergence passes the reciprocal-parameter limit through the
first infinite series. -/
theorem tendsto_deformedLimitingLeftTail
    (A B D E Q : ℂ) (hQ : BaseDomain Q) :
    Tendsto (deformedLimitingLeftTail A B D E Q) atTop
      (𝓝 (limitingLeftTail A B D E Q)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_limitingLeftTail_norm_bound A B D E Q hQ
  have hbound :
      Summable (fun n : ℕ =>
        C * ‖thetaNatTerm (2 * (D * E / (A * B))) Q n‖) :=
    (summable_thetaNatTerm (2 * (D * E / (A * B))) Q hQ).norm.mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLimitingLeftTailTerm A B D E Q N n‖ ≤
          C * ‖thetaNatTerm (2 * (D * E / (A * B))) Q n‖ :=
    Eventually.of_forall
      (norm_deformedLimitingLeftTailTerm_le A B D E Q hQ C hC0 hC)
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_deformedLimitingLeftTailTerm A B D E Q hQ) hdominated
  first | exact ht
        | (have hsimpa_aux := ht; simp [deformedLimitingLeftTail, limitingLeftTail] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := ht; simp [deformedLimitingLeftTail, limitingLeftTail] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta deformedLimitingLeftTail; simpa [deformedLimitingLeftTail, limitingLeftTail] using ht)
        | (delta limitingLeftTail; simpa [deformedLimitingLeftTail, limitingLeftTail] using ht)
        | simpa [deformedLimitingLeftTail, limitingLeftTail] using ht

/-! ## Dominated limit of the transformed Sears series -/

/-- Finite q-Pochhammers whose parameter is shifted by an arbitrary q-power
have one norm bound, uniformly in both the shift and the product length.  The
factorwise disk majorant is sharper than an exponential-in-length estimate. -/
theorem exists_shiftedFinitePoch_norm_bound
    (a Q : ℂ) (hQ : BaseDomain Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖RNotes.Upstream.finiteQPoch (a * Q ^ N) Q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound a Q 1 hQ
  have hC0 : 0 ≤ C := by
    have hzero := hC 0
    exact le_trans (show (0 : ℝ) ≤ 1 by norm_num) (by
      simpa [Chapter01.Entry_1_7_1.pochDiskMajorant] using hzero)
  refine ⟨C, hC0, fun N n => ?_⟩
  have hpow : ‖Q ^ N‖ ≤ (1 : ℝ) := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg Q) hQ.le
  have hfinite :=
    Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
      a Q (Q ^ N) 1 (by norm_num) hpow n
  simpa [mul_comm] using hfinite.trans (hC n)

/-- Shifted infinite product tails also have one two-index norm bound, since
their parameter depends only on the sum of the two shifts and the resulting
one-index sequence converges to one. -/
theorem exists_shiftedProductTail_norm_bound
    (a Q : ℂ) (hQ : BaseDomain Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖qPochhammerInfinity (a * Q ^ N * Q ^ n) Q‖ ≤ C := by
  have ht :
      Tendsto (fun k : ℕ => qPochhammerInfinity (a * Q ^ k) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow a Q hQ
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg (qPochhammerInfinity a Q)).trans
      (hC _ ⟨0, by simp⟩)
  refine ⟨C, hC0, fun N n => ?_⟩
  have hparameter : a * Q ^ N * Q ^ n = a * Q ^ (N + n) := by
    rw [pow_add]
    ring
  rw [hparameter]
  exact hC _ ⟨N + n, rfl⟩

/-- The transformed Sears tail after `C=1/Q^N`.  Its varying upper finite
product and varying lower infinite tail both approach one. -/
noncomputable def deformedLimitingRightTailTerm
    (A B D E Q : ℂ) (N n : ℕ) : ℂ :=
  limitingRightCoefficient A B D Q n *
      RNotes.Upstream.finiteQPoch (D * Q ^ N) Q n * (E / A) ^ n *
    qPochhammerInfinity (D * Q ^ n) Q *
    qPochhammerInfinity ((D * E / B) * Q ^ N * Q ^ n) Q

/-- The transformed Sears tail along the reciprocal-parameter orbit. -/
noncomputable def deformedLimitingRightTail
    (A B D E Q : ℂ) (N : ℕ) : ℂ :=
  ∑' n : ℕ, deformedLimitingRightTailTerm A B D E Q N n

/-- Substituting `C=1/Q^N` into the transformed product-tail `3phi2` gives
the deformed limiting right series term exactly. -/
theorem threePhiTwoTail_transformedInverseParameter_eq_deformedTerm
    (A B D E Q : ℂ) (hB0 : B ≠ 0) (hQ0 : Q ≠ 0) (N n : ℕ) :
    threePhiTwoTailTerm A (D / B) (D / (1 / Q ^ N)) D
        (D * E / (B * (1 / Q ^ N))) Q (E / A) n =
      deformedLimitingRightTailTerm A B D E Q N n := by
  have ht : Q ^ N ≠ 0 := pow_ne_zero N hQ0
  have hupper : D / (1 / Q ^ N) = D * Q ^ N := by
    field_simp [ht]
  have hlower : D * E / (B * (1 / Q ^ N)) = (D * E / B) * Q ^ N := by
    field_simp [hB0, ht]
  rw [hupper, hlower, threePhiTwoTailTerm,
    deformedLimitingRightTailTerm, limitingRightCoefficient]
  ring

/-- The complete transformed product-tail series is the deformed right tail. -/
theorem threePhiTwoTail_transformedInverseParameter_eq_deformed
    (A B D E Q : ℂ) (hB0 : B ≠ 0) (hQ0 : Q ≠ 0) (N : ℕ) :
    threePhiTwoTail A (D / B) (D / (1 / Q ^ N)) D
        (D * E / (B * (1 / Q ^ N))) Q (E / A) =
      deformedLimitingRightTail A B D E Q N := by
  rw [threePhiTwoTail, deformedLimitingRightTail]
  apply tsum_congr
  exact threePhiTwoTail_transformedInverseParameter_eq_deformedTerm
    A B D E Q hB0 hQ0 N

/-- Each fixed transformed summand converges after its two varying
q-Pochhammer factors tend to one. -/
theorem tendsto_deformedLimitingRightTailTerm
    (A B D E Q : ℂ) (hQ : BaseDomain Q) (n : ℕ) :
    Tendsto (fun N : ℕ => deformedLimitingRightTailTerm A B D E Q N n)
      atTop (𝓝 (limitingRightTailTerm A B D E Q n)) := by
  have hfinite := tendsto_finiteQPoch_parameter_qpow D Q hQ n
  have hlower :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity ((D * E / B) * Q ^ N * Q ^ n) Q)
        atTop (𝓝 1) := by
    have ht := tendsto_qPochhammerInfinity_parameter_qpow
      ((D * E / B) * Q ^ n) Q hQ
    have hparameter (N : ℕ) :
        (D * E / B) * Q ^ N * Q ^ n =
          ((D * E / B) * Q ^ n) * Q ^ N := by ring
    simpa [hparameter] using ht
  have hconst :
      Tendsto
        (fun _ : ℕ => limitingRightCoefficient A B D Q n)
        atTop (𝓝 (limitingRightCoefficient A B D Q n)) :=
    tendsto_const_nhds
  have ht :=
    (((((hconst.mul hfinite).mul_const ((E / A) ^ n)).mul_const
      (qPochhammerInfinity (D * Q ^ n) Q))).mul hlower)
  simpa [deformedLimitingRightTailTerm, limitingRightTailTerm] using ht

/-- The varying finite product and varying lower tail contribute only fixed
constants to a geometric majorant. -/
theorem norm_deformedLimitingRightTailTerm_le
    (A B D E Q : ℂ)
    (C₁ C₂ C₃ : ℝ) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ n : ℕ,
      ‖limitingRightCoefficient A B D Q n‖ *
        ‖qPochhammerInfinity (D * Q ^ n) Q‖ ≤ C₁)
    (hC₂ : ∀ N n : ℕ,
      ‖RNotes.Upstream.finiteQPoch (D * Q ^ N) Q n‖ ≤ C₂)
    (hC₃ : ∀ N n : ℕ,
      ‖qPochhammerInfinity ((D * E / B) * Q ^ N * Q ^ n) Q‖ ≤ C₃)
    (N n : ℕ) :
    ‖deformedLimitingRightTailTerm A B D E Q N n‖ ≤
      (C₁ * C₂ * C₃) * ‖E / A‖ ^ n := by
  rw [deformedLimitingRightTailTerm, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow]
  calc
    ‖limitingRightCoefficient A B D Q n‖ *
          ‖RNotes.Upstream.finiteQPoch (D * Q ^ N) Q n‖ *
          ‖E / A‖ ^ n * ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity ((D * E / B) * Q ^ N * Q ^ n) Q‖ =
        (‖limitingRightCoefficient A B D Q n‖ *
            ‖qPochhammerInfinity (D * Q ^ n) Q‖) *
          ‖RNotes.Upstream.finiteQPoch (D * Q ^ N) Q n‖ *
          ‖qPochhammerInfinity ((D * E / B) * Q ^ N * Q ^ n) Q‖ *
          ‖E / A‖ ^ n := by ring
    _ ≤ (C₁ * C₂ * C₃) * ‖E / A‖ ^ n := by
      have hC₃0 : 0 ≤ C₃ :=
        le_trans (norm_nonneg _) (hC₃ 0 0)
      have h₁₂ :
          (‖limitingRightCoefficient A B D Q n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖) *
              ‖RNotes.Upstream.finiteQPoch (D * Q ^ N) Q n‖ ≤
            C₁ * C₂ :=
        mul_le_mul (hC₁ n) (hC₂ N n) (norm_nonneg _) hC₁0
      have h₁₂₃ :
          (‖limitingRightCoefficient A B D Q n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖) *
              ‖RNotes.Upstream.finiteQPoch (D * Q ^ N) Q n‖ *
              ‖qPochhammerInfinity ((D * E / B) * Q ^ N * Q ^ n) Q‖ ≤
            C₁ * C₂ * C₃ :=
        mul_le_mul h₁₂ (hC₃ N n) (norm_nonneg _)
          (mul_nonneg hC₁0 hC₂0)
      exact mul_le_mul_of_nonneg_right h₁₂₃
        (pow_nonneg (norm_nonneg _) n)

/-- Dominated convergence passes the reciprocal-parameter limit through the
transformed infinite series. -/
theorem tendsto_deformedLimitingRightTail
    (A B D E Q : ℂ) (hQ : BaseDomain Q) (hEA : ‖E / A‖ < 1) :
    Tendsto (deformedLimitingRightTail A B D E Q) atTop
      (𝓝 (limitingRightTail A B D E Q)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_limitingRightTail_norm_bound A B D Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_norm_bound D Q hQ
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_shiftedProductTail_norm_bound (D * E / B) Q hQ
  have hbound : Summable (fun n : ℕ =>
      (C₁ * C₂ * C₃) * ‖E / A‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hEA).mul_left
      (C₁ * C₂ * C₃)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLimitingRightTailTerm A B D E Q N n‖ ≤
          (C₁ * C₂ * C₃) * ‖E / A‖ ^ n :=
    Eventually.of_forall
      (norm_deformedLimitingRightTailTerm_le A B D E Q
        C₁ C₂ C₃ hC₁0 hC₂0 hC₁ hC₂ hC₃)
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_deformedLimitingRightTailTerm A B D E Q hQ) hdominated
  first | exact ht
        | (have hsimpa_aux := ht; simp [deformedLimitingRightTail, limitingRightTail] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := ht; simp [deformedLimitingRightTail, limitingRightTail] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta deformedLimitingRightTail; simpa [deformedLimitingRightTail, limitingRightTail] using ht)
        | (delta limitingRightTail; simpa [deformedLimitingRightTail, limitingRightTail] using ht)
        | simpa [deformedLimitingRightTail, limitingRightTail] using ht

/-! ## The rigorous limiting Sears--Thomae transformation -/

/-- Product-tail form of equation (2.1.3).  The source instruction `C → ∞`
is realized along `C_N=1/Q^N`; the two preceding dominated-convergence
theorems justify both infinite-series limits.  As in the underlying
Sears--Thomae proof, `‖A‖<1` is a proof-route condition rather than a claim of
maximal generality. -/
theorem limitingSearsThomae_tail
    (A B D E Q : ℂ) (hQ : BaseDomain Q)
    (hQ0 : Q ≠ 0) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0)
    (hA : ‖A‖ < 1) (hEA : ‖E / A‖ < 1) :
    limitingLeftTail A B D E Q =
      qPochhammerInfinity (E / A) Q *
        limitingRightTail A B D E Q := by
  let K : ℂ := D * E / (A * B)
  have hzTendsto : Tendsto (fun N : ℕ => K * Q ^ N) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ) :
        Tendsto (fun N : ℕ => K * Q ^ N) atTop (𝓝 (K * 0)))
  have hzEventually : ∀ᶠ N : ℕ in atTop, ‖K * Q ^ N‖ < 1 :=
    (tendsto_norm.comp hzTendsto).eventually
      (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  have hequality :
      ∀ᶠ N : ℕ in atTop,
        qPochhammerInfinity (K * Q ^ N) Q *
            deformedLimitingLeftTail A B D E Q N =
          qPochhammerInfinity (E / A) Q *
            deformedLimitingRightTail A B D E Q N := by
    filter_upwards [hzEventually] with N hzN
    have ht : Q ^ N ≠ 0 := pow_ne_zero N hQ0
    have hC0 : 1 / Q ^ N ≠ 0 := one_div_ne_zero ht
    have hbalance :
        K * Q ^ N = D * E / (A * B * (1 / Q ^ N)) := by
      dsimp [K]
      field_simp [hA0, hB0, ht]
    have hsears := SearsThomae.searsThomae_tail
      A B (1 / Q ^ N) D E Q (K * Q ^ N) hQ
        hA0 hB0 hC0 hD0 hE0 hbalance hzN hA hEA
    rw [threePhiTwoTail_inverseParameter_eq_deformed
        A B D E Q hQ0 N,
      threePhiTwoTail_transformedInverseParameter_eq_deformed
        A B D E Q hB0 hQ0 N] at hsears
    exact hsears
  have hleft :
      Tendsto
        (fun N : ℕ => qPochhammerInfinity (K * Q ^ N) Q *
          deformedLimitingLeftTail A B D E Q N)
        atTop (𝓝 (limitingLeftTail A B D E Q)) := by
    have hp := tendsto_qPochhammerInfinity_parameter_qpow K Q hQ
    have hs := tendsto_deformedLimitingLeftTail A B D E Q hQ
    simpa using hp.mul hs
  have hright :
      Tendsto
        (fun N : ℕ => qPochhammerInfinity (E / A) Q *
          deformedLimitingRightTail A B D E Q N)
        atTop
        (𝓝 (qPochhammerInfinity (E / A) Q *
          limitingRightTail A B D E Q)) := by
    exact tendsto_const_nhds.mul
      (tendsto_deformedLimitingRightTail A B D E Q hQ hEA)
  exact tendsto_nhds_unique (hleft.congr' hequality) hright

/-- Denominator-cleared equation (2.1.3) in the source's ordinary series
notation.  Only the genuine lower parameters `D,E` require admissibility;
the temporary parameters used in the limiting proof remain product tails. -/
theorem limitingSearsThomae_crossMultiplied
    (A B D E Q : ℂ) (hQ : BaseDomain Q)
    (hQ0 : Q ≠ 0) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0)
    (hA : ‖A‖ < 1) (hEA : ‖E / A‖ < 1)
    (hD : DenominatorAdmissible D Q)
    (hE : DenominatorAdmissible E Q) :
    qPochhammerInfinity E Q * limitingLeft A B D E Q =
      qPochhammerInfinity (E / A) Q * limitingRight A B D E Q := by
  have htail := limitingSearsThomae_tail A B D E Q hQ hQ0
    hA0 hB0 hD0 hE0 hA hEA
  rw [limitingLeftTail_eq_products_mul A B D E Q hQ hD hE,
    limitingRightTail_eq_product_mul A B D E Q hQ hD] at htail
  have hDinf : qPochhammerInfinity D Q ≠ 0 :=
    infinitePochhammer_ne_zero D Q hQ hD
  apply mul_left_cancel₀ hDinf
  calc
    qPochhammerInfinity D Q *
          (qPochhammerInfinity E Q * limitingLeft A B D E Q) =
        qPochhammerInfinity D Q * qPochhammerInfinity E Q *
          limitingLeft A B D E Q := by ring
    _ = qPochhammerInfinity (E / A) Q *
          (qPochhammerInfinity D Q * limitingRight A B D E Q) := htail
    _ = qPochhammerInfinity D Q *
          (qPochhammerInfinity (E / A) Q *
            limitingRight A B D E Q) := by ring

/-- Absolute convergence of the ordinary left series follows from its
product-tail presentation and nonvanishing of the two genuine lower products. -/
theorem limitingLeft_summable
    (A B D E Q : ℂ) (hQ : BaseDomain Q)
    (hD : DenominatorAdmissible D Q)
    (hE : DenominatorAdmissible E Q) :
    Summable (limitingLeftTerm A B D E Q) := by
  have htail := limitingLeftTail_summable A B D E Q hQ
  have hscaled : Summable (fun n : ℕ =>
      (qPochhammerInfinity D Q * qPochhammerInfinity E Q) *
        limitingLeftTerm A B D E Q n) := by
    apply htail.congr
    intro n
    have hDsplit := qPochhammerInfinity_eq_finite_mul_shift D Q hQ n
    have hEsplit := qPochhammerInfinity_eq_finite_mul_shift E Q hQ n
    have hEuler := finiteEulerPochhammer_ne_zero Q hQ n
    rw [limitingLeftTailTerm, limitingLeftCoefficient, limitingLeftTerm,
      hDsplit, hEsplit]
    field_simp [hEuler, hD n, hE n]
  have hfactor :
      qPochhammerInfinity D Q * qPochhammerInfinity E Q ≠ 0 :=
    mul_ne_zero (infinitePochhammer_ne_zero D Q hQ hD)
      (infinitePochhammer_ne_zero E Q hQ hE)
  exact (summable_mul_left_iff hfactor).mp hscaled

/-- Absolute convergence of the ordinary transformed series follows from
its single product-tail bridge and the geometric argument `E/A`. -/
theorem limitingRight_summable
    (A B D E Q : ℂ) (hQ : BaseDomain Q) (hEA : ‖E / A‖ < 1)
    (hD : DenominatorAdmissible D Q) :
    Summable (limitingRightTerm A B D E Q) := by
  have htail := limitingRightTail_summable A B D E Q hQ hEA
  have hscaled : Summable (fun n : ℕ =>
      qPochhammerInfinity D Q * limitingRightTerm A B D E Q n) := by
    apply htail.congr
    intro n
    have hDsplit := qPochhammerInfinity_eq_finite_mul_shift D Q hQ n
    have hEuler := finiteEulerPochhammer_ne_zero Q hQ n
    rw [limitingRightTailTerm, limitingRightCoefficient, limitingRightTerm,
      hDsplit]
    field_simp [hEuler, hD n]
  have hfactor : qPochhammerInfinity D Q ≠ 0 :=
    infinitePochhammer_ne_zero D Q hQ hD
  exact (summable_mul_left_iff hfactor).mp hscaled

end RNotes.PartII.Chapter02.LimitingSearsThomae


