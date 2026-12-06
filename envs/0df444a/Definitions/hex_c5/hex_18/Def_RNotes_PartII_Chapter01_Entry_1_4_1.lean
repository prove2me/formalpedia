-- Prove2me | Definitions.hex_c5.hex_18.Def_RNotes_PartII_Chapter01_Entry_1_4_1
-- name    : RNotes_PartII_Chapter01_Entry_1_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:27:13.789847+00:00
-- url     : https://prove2.me/theorems/c5185c5a-7998-5262-b2d7-c122f2974e66
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_1
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_1 of the rnote repository at 163a232e.

import Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.1

The source obtains this identity from Theorem 1.2.1 by setting `h = 2`,
`t = k*q²`, and replacing its parameters by

`A = c*q/k`, `B = a*q`, and `C = -b*q²`.

The printed formula contains finite and infinite q-Pochhammer denominators.
Their nonvanishing is not implied by the printed norm conditions, so the
formalization states finite denominator admissibility explicitly, proves a
denominator-cleared identity, and recovers the printed quotient only on the
regular locus.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_1

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/--
The printed local condition: both `a*q` and `k` have positive norm strictly
less than one.
-/
def printedLocalDomain (a k q : ℂ) : Prop :=
  0 < ‖a * q‖ ∧ ‖a * q‖ < 1 ∧ 0 < ‖k‖ ∧ ‖k‖ < 1

/-- The complete norm domain obtained by adjoining the chapter convention. -/
def sourceDomain (a k q : ℂ) : Prop :=
  chapterDomain q ∧ printedLocalDomain a k q

/--
The two non-Euler finite q-Pochhammer denominators in the printed summands
have no zero prefix.
-/
def DenominatorAdmissible (b c q : ℂ) : Prop :=
  Heine.DenominatorAdmissible (c * q) (q ^ 2) ∧
    Heine.DenominatorAdmissible (-b * q) q

/--
The summand multiplied by the infinite-product quotient on the left of
Entry 1.4.1.
-/
noncomputable def leftTerm (a b c k q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (k * q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-b * q / a) q n /
    (RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) (n + 1) *
      RNotes.Upstream.finiteQPoch q q n) *
    a ^ n * q ^ n

/-- The series multiplied by the infinite-product quotient in the source. -/
noncomputable def leftSeries (a b c k q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c k q n

/-- The summand on the right side of Entry 1.4.1. -/
noncomputable def rightTerm (a b c k q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c * q / k) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1)) *
    k ^ n * q ^ (2 * n)

/-- The transformed series on the right side of the source identity. -/
noncomputable def rightSeries (a b c k q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b c k q n

/--
The denominator-cleared form of the printed equation.  It avoids assigning
source meaning to Lean's totalized division at a zero infinite product.
-/
noncomputable def crossMultipliedStatement (a b c k q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q *
      qPochhammerInfinity (c * q) (q ^ 2) *
      leftSeries a b c k q =
    qPochhammerInfinity (-b * q) q *
      qPochhammerInfinity (k * q ^ 2) (q ^ 2) *
      rightSeries a b c k q

/-- The literal quotient identity on its explicit regular locus. -/
noncomputable def regularLocusStatement (a b c k q : ℂ) : Prop :=
  qPochhammerInfinity (-b * q) q ≠ 0 ∧
    qPochhammerInfinity (k * q ^ 2) (q ^ 2) ≠ 0 ∧
    (qPochhammerInfinity (a * q) q *
        qPochhammerInfinity (c * q) (q ^ 2)) /
        (qPochhammerInfinity (-b * q) q *
          qPochhammerInfinity (k * q ^ 2) (q ^ 2)) *
        leftSeries a b c k q =
      rightSeries a b c k q

/-! ## Consequences of the printed norm conditions -/

/-- The printed lower bound on `‖a*q‖` forces `a` to be nonzero. -/
theorem a_ne_zero (a k q : ℂ) (hsource : sourceDomain a k q) :
    a ≠ 0 := by
  intro ha
  simp [sourceDomain, printedLocalDomain, ha] at hsource

/-- The printed lower bound on `‖a*q‖` forces `q` to be nonzero. -/
theorem q_ne_zero (a k q : ℂ) (hsource : sourceDomain a k q) :
    q ≠ 0 := by
  intro hq
  simp [sourceDomain, printedLocalDomain, hq] at hsource

/-- The printed lower bound on `‖k‖` forces `k` to be nonzero. -/
theorem k_ne_zero (a k q : ℂ) (hsource : sourceDomain a k q) :
    k ≠ 0 := by
  intro hk
  simp [sourceDomain, printedLocalDomain, hk] at hsource

/-- The substituted Heine variable `k*q²` remains in the open unit disk. -/
theorem norm_k_mul_q_sq_lt_one (a k q : ℂ)
    (hsource : sourceDomain a k q) :
    ‖k * q ^ 2‖ < 1 := by
  rcases hsource with ⟨hq, _haq0, _haq, _hk0, hk⟩
  rw [norm_mul, norm_pow]
  have hq2le : ‖q‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  nlinarith [norm_nonneg k, pow_nonneg (norm_nonneg q) 2]

/-! ## Exact termwise substitution -/

/--
Adding the first factor to a shifted finite q-Pochhammer product gives
`(-b*q;q)_{2n+1}`.
-/
theorem finite_neg_bq_succ_split (b q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1) =
      (1 + b * q) *
        RNotes.Upstream.finiteQPoch (-b * q ^ 2) q (2 * n) := by
  rw [show 2 * n + 1 = 1 + 2 * n by omega,
    finiteQPoch_add]
  simp only [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one]
  ring_nf

/--
Adding the first factor to a shifted base-`q²` product gives
`(c*q;q²)_{n+1}`.
-/
theorem finite_cq_succ_split (c q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) (n + 1) =
      (1 - c * q) *
        RNotes.Upstream.finiteQPoch (c * q ^ 3) (q ^ 2) n := by
  rw [show n + 1 = 1 + n by omega, finiteQPoch_add]
  simp only [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one]
  ring_nf

/--
Under the source substitution, the left Heine summand is the source's right
summand multiplied by the missing initial factor `1+b*q`.
-/
theorem heine_leftTerm_eq_factor_rightTerm (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) (n : ℕ) :
    Heine.leftTerm (c * q / k) (a * q) (-b * q ^ 2) q
        (k * q ^ 2) n =
      (1 + b * q) * rightTerm a b c k q n := by
  have hq := hsource.1
  have hq2 := Heine.norm_sq_lt_one q hq
  have hshift :=
    finiteQPoch_shift_ne_zero (-b * q) q hden.2
  have hshifted :
      RNotes.Upstream.finiteQPoch (-b * q ^ 2) q (2 * n) ≠ 0 := by
    simpa [pow_two, mul_assoc] using hshift (2 * n)
  have hsourceFinite := hden.2 (2 * n + 1)
  have hsourceFinite' :
      RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) ≠ 0 := by
    simpa [mul_comm] using hsourceFinite
  have hshifted' :
      RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) ≠ 0 := by
    simpa [mul_comm] using hshifted
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hsplit := finite_neg_bq_succ_split b q n
  have hsplit' :
      RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) =
        (1 + q * b) *
          RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) := by
    simpa [mul_comm] using hsplit
  unfold Heine.leftTerm rightTerm
  field_simp [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
  rw [hsplit']
  rw [mul_pow]
  have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by
    rw [← pow_mul]
  rw [hpow]
  ring

/--
Under the source substitution, the transformed Heine summand is the source's
left summand multiplied by the missing initial factor `1-c*q`.
-/
theorem heine_rightTerm_eq_factor_leftTerm (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) (n : ℕ) :
    Heine.rightTerm (c * q / k) (a * q) (-b * q ^ 2) q
        (k * q ^ 2) n =
      (1 - c * q) * leftTerm a b c k q n := by
  have hq := hsource.1
  have ha := a_ne_zero a k q hsource
  have hq0 := q_ne_zero a k q hsource
  have hk := k_ne_zero a k q hsource
  have hq2 := Heine.norm_sq_lt_one q hq
  have hshift :=
    finiteQPoch_shift_ne_zero (c * q) (q ^ 2) hden.1
  have hshifted :
      RNotes.Upstream.finiteQPoch (c * q ^ 3) (q ^ 2) n ≠ 0 := by
    simpa [pow_succ, pow_two, mul_assoc] using hshift n
  have hsourceFinite := hden.1 (n + 1)
  have hsourceFinite' :
      RNotes.Upstream.finiteQPoch (q * c) (q ^ 2) (n + 1) ≠ 0 := by
    simpa [mul_comm] using hsourceFinite
  have hshifted' :
      RNotes.Upstream.finiteQPoch (q ^ 3 * c) (q ^ 2) n ≠ 0 := by
    simpa [mul_comm] using hshifted
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hsplit := finite_cq_succ_split c q n
  have hsplit' :
      RNotes.Upstream.finiteQPoch (q * c) (q ^ 2) (n + 1) =
        (1 - q * c) *
          RNotes.Upstream.finiteQPoch (q ^ 3 * c) (q ^ 2) n := by
    simpa [mul_comm] using hsplit
  have hratio :
      (-b * q ^ 2) / (a * q) = -b * q / a := by
    field_simp [ha, hq0]
  have hproduct :
      (c * q / k) * (k * q ^ 2) = c * q ^ 3 := by
    field_simp [hk]
  unfold Heine.rightTerm leftTerm
  rw [hratio, hproduct]
  field_simp [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
  rw [hsplit']
  rw [mul_pow]
  ring

/--
The source substitution identifies the whole left Heine series with
`(1+b*q)` times the source's right series.
-/
theorem heine_leftSeries_eq_factor_rightSeries (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Heine.leftSeries (c * q / k) (a * q) (-b * q ^ 2) q
        (k * q ^ 2) =
      (1 + b * q) * rightSeries a b c k q := by
  rw [Heine.leftSeries, rightSeries, ← tsum_mul_left]
  apply tsum_congr
  exact heine_leftTerm_eq_factor_rightTerm a b c k q hsource hden

/--
The transformed Heine series becomes `(1-c*q)` times the source's left
series.
-/
theorem heine_rightSeries_eq_factor_leftSeries (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Heine.rightSeries (c * q / k) (a * q) (-b * q ^ 2) q
        (k * q ^ 2) =
      (1 - c * q) * leftSeries a b c k q := by
  rw [Heine.rightSeries, leftSeries, ← tsum_mul_left]
  apply tsum_congr
  exact heine_rightTerm_eq_factor_leftTerm a b c k q hsource hden

/-- The source denominator assumptions imply `1+b*q ≠ 0`. -/
theorem one_add_bq_ne_zero (b c q : ℂ)
    (hden : DenominatorAdmissible b c q) :
    1 + b * q ≠ 0 := by
  intro hfactor
  apply hden.2 1
  rw [show (1 : ℕ) = 2 * 0 + 1 by norm_num,
    finite_neg_bq_succ_split, hfactor]
  simp

/-- The source denominator assumptions imply `1-c*q ≠ 0`. -/
theorem one_sub_cq_ne_zero (b c q : ℂ)
    (hden : DenominatorAdmissible b c q) :
    1 - c * q ≠ 0 := by
  intro hfactor
  apply hden.1 1
  rw [show (1 : ℕ) = 0 + 1 by norm_num,
    finite_cq_succ_split, hfactor]
  simp

/-- The infinite product `(-b*q;q)_∞` splits off its first factor. -/
theorem qPochhammerInfinity_neg_bq_one_step (b q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (-b * q) q =
      (1 + b * q) * qPochhammerInfinity (-b * q ^ 2) q := by
  have h := qPochhammerInfinity_one_step (-b * q) q hq
  simpa [pow_two, mul_assoc] using h

/-- The base-`q²` product `(c*q;q²)_∞` splits off its first factor. -/
theorem qPochhammerInfinity_cq_one_step (c q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (c * q) (q ^ 2) =
      (1 - c * q) * qPochhammerInfinity (c * q ^ 3) (q ^ 2) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have h := qPochhammerInfinity_one_step (c * q) (q ^ 2) hq2
  simpa [pow_succ, pow_two, mul_assoc] using h

/--
The source denominator assumptions shift to the two denominators required by
the specialized Heine transformation.
-/
theorem heineDenominatorAdmissible (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Heine.DenominatorAdmissible (-b * q ^ 2) q ∧
      Heine.DenominatorAdmissible
        ((c * q / k) * (k * q ^ 2)) (q ^ 2) := by
  have hk := k_ne_zero a k q hsource
  constructor
  · first | exact finiteQPoch_shift_ne_zero (-b * q) q hden.2 | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (-b * q) q hden.2
  · have hshift :=
      finiteQPoch_shift_ne_zero (c * q) (q ^ 2) hden.1
    have hproduct :
        (c * q / k) * (k * q ^ 2) = (c * q) * (q ^ 2) := by
      field_simp [hk]
    first | exact hshift | (have hsimpa_aux := hshift; simp [hproduct] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hshift; simp [hproduct] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hproduct] using hshift

/-! ## Analytic convergence of the source series -/

/-- The source's right series is absolutely summable on the explicit domain. -/
theorem rightSeries_summable (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Summable (rightTerm a b c k q) := by
  have hHeineDen := heineDenominatorAdmissible a b c k q hsource hden
  have hHeine :=
    Heine.leftSeries_summable
      (c * q / k) (a * q) (-b * q ^ 2) q (k * q ^ 2)
      hsource.1 hsource.2.2.1 (by
        exact mul_ne_zero
          (a_ne_zero a k q hsource) (q_ne_zero a k q hsource))
      (norm_k_mul_q_sq_lt_one a k q hsource) hHeineDen.1
  have hscaled :
      Summable (fun n : ℕ => (1 + b * q) * rightTerm a b c k q n) := by
    apply hHeine.congr
    exact heine_leftTerm_eq_factor_rightTerm a b c k q hsource hden
  exact (summable_mul_left_iff (one_add_bq_ne_zero b c q hden)).mp hscaled

/-- The source's left series is absolutely summable on the explicit domain. -/
theorem leftSeries_summable (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Summable (leftTerm a b c k q) := by
  have hHeineDen := heineDenominatorAdmissible a b c k q hsource hden
  have hHeine :=
    Heine.rightSeries_summable
      (c * q / k) (a * q) (-b * q ^ 2) q (k * q ^ 2)
      hsource.1 hsource.2.2.1 (norm_k_mul_q_sq_lt_one a k q hsource)
      hHeineDen.2
  have hscaled :
      Summable (fun n : ℕ => (1 - c * q) * leftTerm a b c k q n) := by
    apply hHeine.congr
    exact heine_rightTerm_eq_factor_leftTerm a b c k q hsource hden
  exact (summable_mul_left_iff (one_sub_cq_ne_zero b c q hden)).mp hscaled

/-! ## Source relation and capstone theorems -/

/--
The printed norm conditions do not exclude zeros in the finite
`(c*q;q²)_n` denominator.  Thus finite denominator admissibility is a genuine
domain strengthening, not a proof-engineering convenience.
-/
theorem sourceDomain_not_denominatorAdmissible :
    ∃ a b c k q : ℂ,
      sourceDomain a k q ∧ ¬ DenominatorAdmissible b c q := by
  refine ⟨1, 0, 2, 1 / 2, 1 / 2, ?_, ?_⟩
  · norm_num [sourceDomain, chapterDomain, printedLocalDomain]
  · intro hden
    have h := hden.1 1
    norm_num [RNotes.Upstream.finiteQPoch] at h

/--
The termwise identities above certify that the source formula is exactly the
stated specialization of Theorem 1.2.1, including both shifted first factors.
-/
theorem relationToHeine (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Heine.leftSeries (c * q / k) (a * q) (-b * q ^ 2) q
          (k * q ^ 2) =
        (1 + b * q) * rightSeries a b c k q ∧
      Heine.rightSeries (c * q / k) (a * q) (-b * q ^ 2) q
          (k * q ^ 2) =
        (1 - c * q) * leftSeries a b c k q :=
  ⟨heine_leftSeries_eq_factor_rightSeries a b c k q hsource hden,
    heine_rightSeries_eq_factor_leftSeries a b c k q hsource hden⟩

/--
Entry 1.4.1 in denominator-cleared form, proved by the `h = 2` Heine
transformation and the two first-factor product identities.
-/
theorem crossMultiplied (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    crossMultipliedStatement a b c k q := by
  have hHeineDen := heineDenominatorAdmissible a b c k q hsource hden
  have htransform :=
    Heine.transformation_crossMultiplied
      (c * q / k) (a * q) (-b * q ^ 2) q (k * q ^ 2)
      hsource.1 hsource.2.2.1
      (mul_ne_zero (a_ne_zero a k q hsource) (q_ne_zero a k q hsource))
      (norm_k_mul_q_sq_lt_one a k q hsource)
      hHeineDen.1 hHeineDen.2
  have hproduct :
      (c * q / k) * (k * q ^ 2) = c * q ^ 3 := by
    field_simp [k_ne_zero a k q hsource]
  rw [hproduct] at htransform
  rw [heine_leftSeries_eq_factor_rightSeries a b c k q hsource hden,
    heine_rightSeries_eq_factor_leftSeries a b c k q hsource hden]
    at htransform
  have hbProduct :=
    qPochhammerInfinity_neg_bq_one_step b q hsource.1
  have hcProduct :=
    qPochhammerInfinity_cq_one_step c q hsource.1
  rw [crossMultipliedStatement]
  calc
    qPochhammerInfinity (a * q) q *
          qPochhammerInfinity (c * q) (q ^ 2) *
          leftSeries a b c k q =
        qPochhammerInfinity (a * q) q *
          qPochhammerInfinity (c * q ^ 3) (q ^ 2) *
          ((1 - c * q) * leftSeries a b c k q) := by
      rw [hcProduct]
      ring
    _ = qPochhammerInfinity (-b * q ^ 2) q *
          qPochhammerInfinity (k * q ^ 2) (q ^ 2) *
          ((1 + b * q) * rightSeries a b c k q) :=
      htransform.symm
    _ = qPochhammerInfinity (-b * q) q *
          qPochhammerInfinity (k * q ^ 2) (q ^ 2) *
          rightSeries a b c k q := by
      rw [hbProduct]
      ring

/--
On the explicit product regular locus, cancellation in the cleared identity
recovers the quotient printed in Entry 1.4.1.
-/
theorem regularLocus (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    regularLocusStatement a b c k q := by
  have hbInf :
      qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) q hsource.1 hden.2
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  have hkq2 := norm_k_mul_q_sq_lt_one a k q hsource
  have hkInf :
      qPochhammerInfinity (k * q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (k * q ^ 2) (q ^ 2) hkq2 hq2
  refine ⟨hbInf, hkInf, ?_⟩
  have hcross := crossMultiplied a b c k q hsource hden
  rw [crossMultipliedStatement] at hcross
  change
    ((qPochhammerInfinity (a * q) q *
        qPochhammerInfinity (c * q) (q ^ 2)) /
        (qPochhammerInfinity (-b * q) q *
          qPochhammerInfinity (k * q ^ 2) (q ^ 2))) *
        leftSeries a b c k q =
      rightSeries a b c k q
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero hbInf hkInf)).mpr
  simpa [mul_comm, mul_left_comm, mul_assoc] using hcross

end RNotes.PartII.Chapter01.Entry_1_4_1


