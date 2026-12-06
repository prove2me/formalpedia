-- Prove2me | Definitions.hex_ee.hex_09.Def_RNotes_PartII_Chapter02_SearsThomae
-- name    : RNotes_PartII_Chapter02_SearsThomae
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:19:40.092034+00:00
-- url     : https://prove2.me/theorems/ee095b00-1342-5077-8590-2986ca54dda5
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.SearsThomae
-- statement:
--   Support module `RNotes.PartII.Chapter02.SearsThomae` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.SearsThomae of the rnote repository at 163a232e.

import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss
import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Sears--Thomae transformation

This file develops the transformation used throughout Part II, Chapter 2:

```text
  3phi2(A,B,C; D,E; Q, D*E/(A*B*C))
    = (E/A,D*E/(B*C);Q)_infinity
        / (E,D*E/(A*B*C);Q)_infinity
      * 3phi2(A,D/B,D/C; D,D*E/(B*C); Q, E/A).
```

The proof route is elementary.  A q-Gauss summation is inserted into each
row of an absolutely summable double series.  Interchanging the two indices
gives a second form of Sears' transformation; applying that form twice to
the same intermediate series and cancelling the common products gives the
displayed transformation.  Entry 2.2.1 will then be a direct specialization
at `Q = q^2`.

The analytic transformation proved here assumes `‖A‖ < 1` because the
second double-series evaluation uses `A` as a summation argument.  Thus it
is the version of (2.1.1) needed for Entry 2.2.1, not a claim of maximal
generality.  In that specialization `A = q^2`, so the assumption follows
from the chapter hypothesis and does not strengthen the entry's corrected
domain.

Finite denominator regularity is explicit.  This matters for the notebook:
the printed bound on the series argument controls convergence but does not
exclude poles of a finite denominator.
-/

namespace RNotes.PartII.Chapter02.SearsThomae

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide restriction on the base of every basic hypergeometric
series and infinite q-Pochhammer product. -/
def BaseDomain (Q : ℂ) : Prop := ‖Q‖ < 1

/-- No finite q-Pochhammer denominator in the indicated parameter family
vanishes. -/
def DenominatorAdmissible (x Q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0

/-- A term of the ordinary `3phi2` series. -/
noncomputable def threePhiTwoTerm
    (A B C D E Q z : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch A Q n *
      RNotes.Upstream.finiteQPoch B Q n *
      RNotes.Upstream.finiteQPoch C Q n /
    (RNotes.Upstream.finiteQPoch Q Q n *
      RNotes.Upstream.finiteQPoch D Q n *
      RNotes.Upstream.finiteQPoch E Q n) * z ^ n

/-- The ordinary analytic `3phi2` series. -/
noncomputable def threePhiTwo
    (A B C D E Q z : ℂ) : ℂ :=
  ∑' n : ℕ, threePhiTwoTerm A B C D E Q z n

/-- The denominator hypotheses and geometric bound needed by the analytic
`3phi2` series. -/
def SeriesDomain (D E Q z : ℂ) : Prop :=
  BaseDomain Q ∧ ‖z‖ < 1 ∧
    DenominatorAdmissible D Q ∧ DenominatorAdmissible E Q

/-- Finite denominator admissibility implies nonvanishing of the associated
infinite q-Pochhammer product. -/
theorem infinitePochhammer_ne_zero (x Q : ℂ)
    (hQ : BaseDomain Q) (hx : DenominatorAdmissible x Q) :
    qPochhammerInfinity x Q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch x Q hQ hx

/-- An ordinary `3phi2` is absolutely summable whenever its argument lies in
the open unit disk and both lower-parameter families avoid finite poles.
The finite-product coefficient converges, hence is bounded, and the remaining
factor is geometric. -/
theorem threePhiTwo_summable
    (A B C D E Q z : ℂ) (h : SeriesDomain D E Q z) :
    Summable (threePhiTwoTerm A B C D E Q z) := by
  rcases h with ⟨hQ, hz, hD, hE⟩
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch A Q n *
        RNotes.Upstream.finiteQPoch B Q n *
        RNotes.Upstream.finiteQPoch C Q n /
      (RNotes.Upstream.finiteQPoch Q Q n *
        RNotes.Upstream.finiteQPoch D Q n *
        RNotes.Upstream.finiteQPoch E Q n)
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity A Q * qPochhammerInfinity B Q *
              qPochhammerInfinity C Q) /
            (qPochhammerInfinity Q Q * qPochhammerInfinity D Q *
              qPochhammerInfinity E Q))) := by
    apply
      (((tendsto_finiteQPoch_atTop A Q hQ).mul
          (tendsto_finiteQPoch_atTop B Q hQ)).mul
        (tendsto_finiteQPoch_atTop C Q hQ)).div
      (((tendsto_finiteQPoch_atTop Q Q hQ).mul
          (tendsto_finiteQPoch_atTop D Q hQ)).mul
        (tendsto_finiteQPoch_atTop E Q hQ))
    exact mul_ne_zero
      (mul_ne_zero (eulerPochhammerInfinity_ne_zero Q hQ)
        (infinitePochhammer_ne_zero D Q hQ hD))
      (infinitePochhammer_ne_zero E Q hQ hE)
  obtain ⟨K, hK⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_norm_le
  have hmajor : Summable (fun n : ℕ => K * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left K
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [threePhiTwoTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (hK (coefficient n) ⟨n, rfl⟩)
    (pow_nonneg (norm_nonneg z) n)

/-- A term of the ordinary `2phi1` series.  This conventional parameterization
is the form of q-Gauss used in the elementary proof of Sears--Thomae. -/
noncomputable def twoPhiOneTerm
    (U V W Q z : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch U Q n *
      RNotes.Upstream.finiteQPoch V Q n /
    (RNotes.Upstream.finiteQPoch W Q n *
      RNotes.Upstream.finiteQPoch Q Q n) * z ^ n

/-- The ordinary analytic `2phi1` series. -/
noncomputable def twoPhiOne (U V W Q z : ℂ) : ℂ :=
  ∑' n : ℕ, twoPhiOneTerm U V W Q z n

/-- q-Gauss in the conventional parameterization and denominator-cleared
form.  It is a direct interface to the already audited Entry 1.3.1 theorem:

```text
  (W/V,W/U;Q)_infinity
    = (W,W/(U*V);Q)_infinity
        * 2phi1(U,V;W;Q,W/(U*V)).
```
-/
theorem qGauss_crossMultiplied (U V W Q : ℂ)
    (hQ : BaseDomain Q) (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : ‖W / (U * V)‖ < 1)
    (hW : DenominatorAdmissible W Q) :
    qPochhammerInfinity (W / V) Q *
        qPochhammerInfinity (W / U) Q =
      qPochhammerInfinity W Q *
        qPochhammerInfinity (W / (U * V)) Q *
        twoPhiOne U V W Q (W / (U * V)) := by
  have hsource :
      RNotes.PartII.Chapter01.QGauss.sourceDomain
        W (1 / U) (1 / V) Q := by
    refine ⟨hQ, ?_, ?_⟩
    · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hz
    · exact mul_ne_zero (one_div_ne_zero hU) (one_div_ne_zero hV)
  have hcross := RNotes.PartII.Chapter01.QGauss.crossMultiplied
    W (1 / U) (1 / V) Q hsource hW
  have hWU : W * (1 / U) = W / U := by ring
  have hWV : W * (1 / V) = W / V := by ring
  have hratio : W * (1 / U) * (1 / V) = W / (U * V) := by
    field_simp [hU, hV]
  have hratio' : W * (U⁻¹ * V⁻¹) = W / (U * V) := by
    field_simp [hU, hV]
  rw [RNotes.PartII.Chapter01.QGauss.crossMultipliedStatement] at hcross
  first | exact hcross
        | (have hsimpa_aux := hcross; simp only [RNotes.PartII.Chapter01.QGauss.series, RNotes.PartII.Chapter01.QGauss.term, twoPhiOne, twoPhiOneTerm, one_div, inv_inv, hWU, hWV, hratio, hratio', mul_assoc] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hcross; simp only [RNotes.PartII.Chapter01.QGauss.series, RNotes.PartII.Chapter01.QGauss.term, twoPhiOne, twoPhiOneTerm, one_div, inv_inv, hWU, hWV, hratio, hratio', mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux)
        | simpa only [RNotes.PartII.Chapter01.QGauss.series, RNotes.PartII.Chapter01.QGauss.term, twoPhiOne, twoPhiOneTerm, one_div, inv_inv, hWU, hWV, hratio, hratio', mul_assoc] using hcross

/-- A term of denominator-free q-Gauss.  The lower product is retained as its
infinite tail instead of being divided by a finite prefix. -/
noncomputable def qGaussTailTerm
    (U V W Q z : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch U Q n *
      RNotes.Upstream.finiteQPoch V Q n /
    RNotes.Upstream.finiteQPoch Q Q n * z ^ n *
    qPochhammerInfinity (W * Q ^ n) Q

/-- The denominator-free q-Gauss series.  It remains meaningful when the
temporary lower parameter is a power of `Q`. -/
noncomputable def qGaussTailSeries (U V W Q z : ℂ) : ℂ :=
  ∑' n : ℕ, qGaussTailTerm U V W Q z n

/-- Product-tail q-Gauss is absolutely summable for arbitrary upper and lower
parameters once its geometric argument lies in the open unit disk.  Both the
finite-product coefficient and the shifted infinite tail converge, hence are
bounded independently of the summation index. -/
theorem qGaussTail_summable (U V W Q z : ℂ)
    (hQ : BaseDomain Q) (hz : ‖z‖ < 1) :
    Summable (qGaussTailTerm U V W Q z) := by
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch U Q n *
        RNotes.Upstream.finiteQPoch V Q n /
      RNotes.Upstream.finiteQPoch Q Q n
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity U Q * qPochhammerInfinity V Q) /
            qPochhammerInfinity Q Q)) := by
    apply
      ((tendsto_finiteQPoch_atTop U Q hQ).mul
        (tendsto_finiteQPoch_atTop V Q hQ)).div
      (tendsto_finiteQPoch_atTop Q Q hQ)
      (eulerPochhammerInfinity_ne_zero Q hQ)
  have htail :
      Tendsto (fun n : ℕ => qPochhammerInfinity (W * Q ^ n) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow W Q hQ
  obtain ⟨K, hK⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_norm_le
  obtain ⟨L, hL⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => qPochhammerInfinity (W * Q ^ n) Q) htail).exists_norm_le
  have hK0 : 0 ≤ K :=
    (norm_nonneg (coefficient 0)).trans (hK (coefficient 0) ⟨0, rfl⟩)
  have hL0 : 0 ≤ L :=
    (norm_nonneg (qPochhammerInfinity W Q)).trans
      (hL (qPochhammerInfinity W Q) ⟨0, by simp⟩)
  have hmajor : Summable (fun n : ℕ => (K * L) * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (K * L)
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [qGaussTailTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖RNotes.Upstream.finiteQPoch U Q n *
          RNotes.Upstream.finiteQPoch V Q n /
        RNotes.Upstream.finiteQPoch Q Q n‖ * ‖z‖ ^ n *
          ‖qPochhammerInfinity (W * Q ^ n) Q‖ =
        (‖coefficient n‖ *
          ‖qPochhammerInfinity (W * Q ^ n) Q‖) * ‖z‖ ^ n := by ring
    _ ≤ (K * L) * ‖z‖ ^ n := by
      have hproduct := mul_le_mul (hK (coefficient n) ⟨n, rfl⟩)
        (hL (qPochhammerInfinity (W * Q ^ n) Q) ⟨n, rfl⟩)
        (norm_nonneg _) hK0
      exact mul_le_mul_of_nonneg_right hproduct
        (pow_nonneg (norm_nonneg z) n)

/-- The local telescoping identity behind denominator-free q-Gauss.  The
infinite tail absorbs the potentially singular lower finite product, while
the two upper recurrences supply the factors in the parameter shift
`W ↦ W*Q`. -/
private lemma qGauss_tail_scalar_identity
    (U V W r : ℂ) (hU : U ≠ 0) (hV : V ≠ 0) :
    (1 - W / (U * V)) * (1 - W * r) -
        (1 - W / U) * (1 - W / V) * r =
      (1 - r) * (1 - W * r) -
        (1 - U * r) * (1 - V * r) * (W / (U * V)) := by
  field_simp [hU, hV]
  ring

/-- Cancelling a nonzero common scalar after a finite-prefix split keeps the
product-tail algebra in the denominator-free form needed by the telescope. -/
private lemma cancel_product_denominator
    (A B c : ℂ) (hB : B ≠ 0) (hc : c ≠ 0) :
    c * (A / (B * c)) = A / B := by
  field_simp [hB, hc]

/-- The denominator-free q-Gauss summands satisfy a first-order telescoping
law.  Summing in `n` turns the right side into its two boundary terms and
therefore produces the parameter shift `W ↦ W*Q`. -/
theorem qGaussTail_term_telescope
    (U V W Q z : ℂ) (n : ℕ) (hQ : BaseDomain Q)
    (hU : U ≠ 0) (hV : V ≠ 0) (hz : z = W / (U * V)) :
    (1 - z) * qGaussTailTerm U V W Q z n -
        (1 - W / U) * (1 - W / V) *
          qGaussTailTerm U V (W * Q) Q (z * Q) n =
      (1 - Q ^ n) * qGaussTailTerm U V W Q z n -
        (1 - Q ^ (n + 1)) * qGaussTailTerm U V W Q z (n + 1) := by
  subst z
  have htail := qPochhammerInfinity_eq_finite_mul_shift
    (W * Q ^ n) Q hQ 1
  have htail' :
      qPochhammerInfinity (W * Q ^ n) Q =
        (1 - W * Q ^ n) *
          qPochhammerInfinity (W * Q ^ (n + 1)) Q := by
    simpa [pow_succ, mul_assoc] using htail
  have hshift : (W * Q) * Q ^ n = W * Q ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hEuler := finiteEulerPochhammer_ne_zero Q hQ n
  have hEulerSucc := finiteEulerPochhammer_ne_zero Q hQ (n + 1)
  have hQfactor : 1 - Q ^ (n + 1) ≠ 0 := by
    intro hzero
    apply hEulerSucc
    rw [RNotes.Upstream.finiteQPoch_succ]
    rw [pow_succ] at hzero
    rw [show Q * Q ^ n = Q ^ n * Q by ring, hzero, mul_zero]
  have hcoefficientNext :
      (1 - Q ^ (n + 1)) *
          (RNotes.Upstream.finiteQPoch U Q (n + 1) *
              RNotes.Upstream.finiteQPoch V Q (n + 1) /
            RNotes.Upstream.finiteQPoch Q Q (n + 1)) =
        (RNotes.Upstream.finiteQPoch U Q n *
              RNotes.Upstream.finiteQPoch V Q n /
            RNotes.Upstream.finiteQPoch Q Q n) *
          (1 - U * Q ^ n) * (1 - V * Q ^ n) := by
    rw [RNotes.Upstream.finiteQPoch_succ,
      RNotes.Upstream.finiteQPoch_succ,
      RNotes.Upstream.finiteQPoch_succ]
    rw [show Q * Q ^ n = Q ^ (n + 1) by rw [pow_succ]; ring]
    calc
      (1 - Q ^ (n + 1)) *
          (RNotes.Upstream.finiteQPoch U Q n * (1 - U * Q ^ n) *
              (RNotes.Upstream.finiteQPoch V Q n * (1 - V * Q ^ n)) /
            (RNotes.Upstream.finiteQPoch Q Q n * (1 - Q ^ (n + 1)))) =
          (RNotes.Upstream.finiteQPoch U Q n * (1 - U * Q ^ n) *
              (RNotes.Upstream.finiteQPoch V Q n * (1 - V * Q ^ n))) /
            RNotes.Upstream.finiteQPoch Q Q n :=
        cancel_product_denominator _ _ _ hEuler hQfactor
      _ = _ := by ring
  let common : ℂ :=
    (RNotes.Upstream.finiteQPoch U Q n *
          RNotes.Upstream.finiteQPoch V Q n /
        RNotes.Upstream.finiteQPoch Q Q n) *
      (W / (U * V)) ^ n *
        qPochhammerInfinity (W * Q ^ (n + 1)) Q
  have hcurrent :
      qGaussTailTerm U V W Q (W / (U * V)) n =
        common * (1 - W * Q ^ n) := by
    unfold qGaussTailTerm common
    rw [htail']
    ring
  have hshifted :
      qGaussTailTerm U V (W * Q) Q (W / (U * V) * Q) n =
        common * Q ^ n := by
    unfold qGaussTailTerm common
    rw [hshift, mul_pow]
    ring
  have hnext :
      (1 - Q ^ (n + 1)) *
          qGaussTailTerm U V W Q (W / (U * V)) (n + 1) =
        common * (1 - U * Q ^ n) * (1 - V * Q ^ n) *
          (W / (U * V)) := by
    unfold qGaussTailTerm
    calc
      (1 - Q ^ (n + 1)) *
          ((RNotes.Upstream.finiteQPoch U Q (n + 1) *
                RNotes.Upstream.finiteQPoch V Q (n + 1) /
              RNotes.Upstream.finiteQPoch Q Q (n + 1)) *
            (W / (U * V)) ^ (n + 1) *
              qPochhammerInfinity (W * Q ^ (n + 1)) Q) =
          ((1 - Q ^ (n + 1)) *
            (RNotes.Upstream.finiteQPoch U Q (n + 1) *
                RNotes.Upstream.finiteQPoch V Q (n + 1) /
              RNotes.Upstream.finiteQPoch Q Q (n + 1))) *
            (W / (U * V)) ^ (n + 1) *
              qPochhammerInfinity (W * Q ^ (n + 1)) Q := by ring
      _ = ((RNotes.Upstream.finiteQPoch U Q n *
                RNotes.Upstream.finiteQPoch V Q n /
              RNotes.Upstream.finiteQPoch Q Q n) *
            (1 - U * Q ^ n) * (1 - V * Q ^ n)) *
          (W / (U * V)) ^ (n + 1) *
            qPochhammerInfinity (W * Q ^ (n + 1)) Q := by rw [hcoefficientNext]
      _ = common * (1 - U * Q ^ n) * (1 - V * Q ^ n) *
          (W / (U * V)) := by
        unfold common
        rw [pow_succ]
        ring
  rw [hcurrent, hshifted, hnext]
  calc
    (1 - W / (U * V)) * (common * (1 - W * Q ^ n)) -
          (1 - W / U) * (1 - W / V) * (common * Q ^ n) =
        common *
          ((1 - W / (U * V)) * (1 - W * Q ^ n) -
            (1 - W / U) * (1 - W / V) * Q ^ n) := by ring
    _ = common *
          ((1 - Q ^ n) * (1 - W * Q ^ n) -
            (1 - U * Q ^ n) * (1 - V * Q ^ n) *
              (W / (U * V))) := by
      rw [qGauss_tail_scalar_identity U V W (Q ^ n) hU hV]
    _ = (1 - Q ^ n) * (common * (1 - W * Q ^ n)) -
        common * (1 - U * Q ^ n) * (1 - V * Q ^ n) *
          (W / (U * V)) := by ring

/-- Summing the local telescope gives the first-order parameter-shift equation
for product-tail q-Gauss.  Absolute summability justifies both scalar
multiplications and the removal of the shifted initial term. -/
theorem qGaussTailSeries_functional
    (U V W Q z : ℂ) (hQ : BaseDomain Q)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : z = W / (U * V)) (hznorm : ‖z‖ < 1) :
    (1 - z) * qGaussTailSeries U V W Q z =
      (1 - W / U) * (1 - W / V) *
        qGaussTailSeries U V (W * Q) Q (z * Q) := by
  have hzQnorm : ‖z * Q‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg z) hznorm hQ.le
  have hsum := qGaussTail_summable U V W Q z hQ hznorm
  have hsumShift := qGaussTail_summable U V (W * Q) Q (z * Q) hQ hzQnorm
  let difference : ℕ → ℂ := fun n =>
    (1 - z) * qGaussTailTerm U V W Q z n -
      (1 - W / U) * (1 - W / V) *
        qGaussTailTerm U V (W * Q) Q (z * Q) n
  let telescoper : ℕ → ℂ := fun n =>
    (1 - Q ^ n) * qGaussTailTerm U V W Q z n
  have hdifference : Summable difference :=
    (hsum.mul_left (1 - z)).sub
      (hsumShift.mul_left ((1 - W / U) * (1 - W / V)))
  have hQterm :
      Summable (fun n : ℕ => Q ^ n * qGaussTailTerm U V W Q z n) := by
    refine hsum.norm.of_norm_bounded ?_
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg Q) hQ.le)
  have htelescoper : Summable telescoper := by
    apply (hsum.sub hQterm).congr
    intro n
    simp only [telescoper]
    ring
  have htelescoperShift : Summable (fun n : ℕ => telescoper (n + 1)) := by
    simpa [Function.comp_def] using
      htelescoper.comp_injective Nat.succ_injective
  have hsumDifference : (∑' n : ℕ, difference n) = 0 := by
    calc
      (∑' n : ℕ, difference n) =
          ∑' n : ℕ, (telescoper n - telescoper (n + 1)) :=
        tsum_congr fun n =>
          qGaussTail_term_telescope U V W Q z n hQ hU hV hz
      _ = (∑' n : ℕ, telescoper n) -
          ∑' n : ℕ, telescoper (n + 1) :=
        htelescoper.tsum_sub htelescoperShift
      _ = 0 := by
        rw [htelescoper.tsum_eq_zero_add]
        simp [telescoper, qGaussTailTerm]
  have hsumDifference' :
      (∑' n : ℕ, difference n) =
        (1 - z) * qGaussTailSeries U V W Q z -
          (1 - W / U) * (1 - W / V) *
            qGaussTailSeries U V (W * Q) Q (z * Q) := by
    change (∑' n : ℕ,
      ((1 - z) * qGaussTailTerm U V W Q z n -
        (1 - W / U) * (1 - W / V) *
          qGaussTailTerm U V (W * Q) Q (z * Q) n)) = _
    rw [(hsum.mul_left (1 - z)).tsum_sub
      (hsumShift.mul_left ((1 - W / U) * (1 - W / V)))]
    rw [hsum.tsum_mul_left, hsumShift.tsum_mul_left]
    rfl
  apply sub_eq_zero.mp
  rw [← hsumDifference']
  exact hsumDifference

/-- Multiplying the series shift by the corresponding infinite product gives
the same recurrence as the target product
`(W/U,W/V;Q)_infinity`. -/
theorem qGaussProductTail_functional
    (U V W Q z : ℂ) (hQ : BaseDomain Q)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : z = W / (U * V)) (hznorm : ‖z‖ < 1) :
    qPochhammerInfinity z Q * qGaussTailSeries U V W Q z =
      (1 - W / U) * (1 - W / V) *
        (qPochhammerInfinity (z * Q) Q *
          qGaussTailSeries U V (W * Q) Q (z * Q)) := by
  have hseries := qGaussTailSeries_functional
    U V W Q z hQ hU hV hz hznorm
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift z Q hQ 1
  have hsplit' :
      qPochhammerInfinity z Q =
        (1 - z) * qPochhammerInfinity (z * Q) Q := by
    simpa using hsplit
  rw [hsplit']
  calc
    (1 - z) * qPochhammerInfinity (z * Q) Q *
          qGaussTailSeries U V W Q z =
        qPochhammerInfinity (z * Q) Q *
          ((1 - z) * qGaussTailSeries U V W Q z) := by ring
    _ = qPochhammerInfinity (z * Q) Q *
          ((1 - W / U) * (1 - W / V) *
            qGaussTailSeries U V (W * Q) Q (z * Q)) := by rw [hseries]
    _ = (1 - W / U) * (1 - W / V) *
          (qPochhammerInfinity (z * Q) Q *
            qGaussTailSeries U V (W * Q) Q (z * Q)) := by ring

/-- The denominator-free side of q-Gauss, packaged as a function of its lower
parameter. -/
noncomputable def qGaussProductTailValue (U V W Q : ℂ) : ℂ :=
  qPochhammerInfinity (W / (U * V)) Q *
    qGaussTailSeries U V W Q (W / (U * V))

/-- The packaged product-tail value has the same first-order recurrence as
the product `(W/U,W/V;Q)_infinity`. -/
theorem qGaussProductTailValue_functional
    (U V W Q : ℂ) (hQ : BaseDomain Q)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : ‖W / (U * V)‖ < 1) :
    qGaussProductTailValue U V W Q =
      (1 - W / U) * (1 - W / V) *
        qGaussProductTailValue U V (W * Q) Q := by
  have hshift : W / (U * V) * Q = (W * Q) / (U * V) := by ring
  simpa only [qGaussProductTailValue, hshift] using
    qGaussProductTail_functional U V W Q (W / (U * V))
      hQ hU hV rfl hz

/-- Finite iteration of the product-tail q-Gauss recurrence. -/
theorem qGaussProductTailValue_iterate
    (U V W Q : ℂ) (hQ : BaseDomain Q)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : ‖W / (U * V)‖ < 1) (N : ℕ) :
    qGaussProductTailValue U V W Q =
      RNotes.Upstream.finiteQPoch (W / U) Q N *
        RNotes.Upstream.finiteQPoch (W / V) Q N *
        qGaussProductTailValue U V (W * Q ^ N) Q := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hzN : ‖(W * Q ^ N) / (U * V)‖ < 1 := by
        have hnorm :
            ‖(W * Q ^ N) / (U * V)‖ =
              ‖W / (U * V)‖ * ‖Q‖ ^ N := by
          rw [norm_div, norm_mul, norm_pow, norm_div]
          ring
        have hpow := pow_le_one₀ (norm_nonneg Q) hQ.le (n := N)
        rw [hnorm]
        calc
          ‖W / (U * V)‖ * ‖Q‖ ^ N ≤
              ‖W / (U * V)‖ * 1 := by gcongr
          _ = ‖W / (U * V)‖ := by ring
          _ < 1 := hz
      have hfunctional := qGaussProductTailValue_functional
        U V (W * Q ^ N) Q hQ hU hV hzN
      rw [ih, hfunctional,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have hWU : (W * Q ^ N) / U = (W / U) * Q ^ N := by ring
      have hWV : (W * Q ^ N) / V = (W / V) * Q ^ N := by ring
      have hWshift : W * Q ^ N * Q = W * Q ^ (N + 1) := by
        rw [pow_succ]
        ring
      rw [hWU, hWV, hWshift]
      ring

/-- Shifting the lower parameter and the geometric argument together sends
the product-tail q-Gauss series to its constant term.  A single geometric
majorant controls all shifted series. -/
theorem tendsto_qGaussTailSeries_parameter_qpow
    (U V W Q z : ℂ) (hQ : BaseDomain Q) (hz : ‖z‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        qGaussTailSeries U V (W * Q ^ N) Q (z * Q ^ N))
      atTop (𝓝 1) := by
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch U Q n *
        RNotes.Upstream.finiteQPoch V Q n /
      RNotes.Upstream.finiteQPoch Q Q n
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity U Q * qPochhammerInfinity V Q) /
            qPochhammerInfinity Q Q)) := by
    exact
      ((tendsto_finiteQPoch_atTop U Q hQ).mul
        (tendsto_finiteQPoch_atTop V Q hQ)).div
        (tendsto_finiteQPoch_atTop Q Q hQ)
        (eulerPochhammerInfinity_ne_zero Q hQ)
  obtain ⟨C, hCpos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_pos_norm_le
  have htailTendsto := tendsto_qPochhammerInfinity_parameter_qpow W Q hQ
  obtain ⟨D, hD⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun k : ℕ => qPochhammerInfinity (W * Q ^ k) Q)
      htailTendsto).exists_norm_le
  have hDnonneg : 0 ≤ D :=
    (norm_nonneg (qPochhammerInfinity W Q)).trans
      (hD (qPochhammerInfinity W Q) ⟨0, by simp⟩)
  have hbound : Summable (fun n : ℕ => (C * D) * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (C * D)
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have htermEq (N n : ℕ) :
      qGaussTailTerm U V (W * Q ^ N) Q (z * Q ^ N) n =
        coefficient n * (z * Q ^ N) ^ n *
          qPochhammerInfinity (W * Q ^ (N + n)) Q := by
    unfold qGaussTailTerm coefficient
    congr 2
    rw [pow_add]
    ring
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ =>
          qGaussTailTerm U V (W * Q ^ N) Q (z * Q ^ N) n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        simpa [qGaussTailTerm, limitTerm] using htailTendsto
    | succ n =>
        have hQpow : ‖Q ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero n)
        have hpow :
            Tendsto (fun N : ℕ => (z * Q ^ N) ^ (n + 1))
              atTop (𝓝 0) := by
          have ht :=
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQpow).mul_const
              (z ^ (n + 1))
          have hpowEq (N : ℕ) :
              (z * Q ^ N) ^ (n + 1) =
                (Q ^ (n + 1)) ^ N * z ^ (n + 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
            ring
          simpa [hpowEq] using ht
        have htailShift :
            Tendsto
              (fun N : ℕ => qPochhammerInfinity (W * Q ^ (N + (n + 1))) Q)
              atTop (𝓝 1) := by
          simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using
            htailTendsto.comp (tendsto_add_atTop_nat (n + 1))
        have hcoefficientConst :
            Tendsto (fun _ : ℕ => coefficient (n + 1)) atTop
              (𝓝 (coefficient (n + 1))) :=
          tendsto_const_nhds
        have ht := (hcoefficientConst.mul hpow).mul htailShift
        simpa [limitTerm] using ht.congr' <|
          Eventually.of_forall fun N => (htermEq N (n + 1)).symm
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖qGaussTailTerm U V (W * Q ^ N) Q (z * Q ^ N) n‖ ≤
          (C * D) * ‖z‖ ^ n := by
    exact Eventually.of_forall fun N n => by
      rw [htermEq, norm_mul, norm_mul, norm_pow]
      have hQpow : ‖Q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg Q) hQ.le
      have harg : ‖z * Q ^ N‖ ≤ ‖z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg z) hQpow
      have hcoeffTail :
          ‖coefficient n‖ *
              ‖qPochhammerInfinity (W * Q ^ (N + n)) Q‖ ≤ C * D :=
        mul_le_mul (hC _ ⟨n, rfl⟩) (hD _ ⟨N + n, rfl⟩)
          (norm_nonneg _) hCpos.le
      calc
        ‖coefficient n‖ * ‖z * Q ^ N‖ ^ n *
              ‖qPochhammerInfinity (W * Q ^ (N + n)) Q‖ =
            (‖coefficient n‖ *
              ‖qPochhammerInfinity (W * Q ^ (N + n)) Q‖) *
              ‖z * Q ^ N‖ ^ n := by ring
        _ ≤ (C * D) * ‖z‖ ^ n :=
          mul_le_mul hcoeffTail
            (pow_le_pow_left₀ (norm_nonneg _) harg n)
            (pow_nonneg (norm_nonneg _) n)
            (mul_nonneg hCpos.le hDnonneg)
  have ht := tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [qGaussTailSeries, limitTerm] using ht

/-- The packaged product-tail value tends to one when its lower parameter is
shifted to zero. -/
theorem tendsto_qGaussProductTailValue_parameter_qpow
    (U V W Q : ℂ) (hQ : BaseDomain Q)
    (hz : ‖W / (U * V)‖ < 1) :
    Tendsto
      (fun N : ℕ => qGaussProductTailValue U V (W * Q ^ N) Q)
      atTop (𝓝 1) := by
  have hproduct :=
    tendsto_qPochhammerInfinity_parameter_qpow (W / (U * V)) Q hQ
  have hseries := tendsto_qGaussTailSeries_parameter_qpow
    U V W Q (W / (U * V)) hQ hz
  have hparameter (N : ℕ) :
      (W * Q ^ N) / (U * V) = (W / (U * V)) * Q ^ N := by ring
  simpa only [qGaussProductTailValue, hparameter, one_mul] using
    hproduct.mul hseries

/-- Denominator-free q-Gauss with no norm restriction on either upper
parameter.  The functional equation is iterated to a vanishing lower
parameter; finite q-Pochhammer convergence and the preceding dominated limit
identify the two limits. -/
theorem qGauss_productTail_general (U V W Q : ℂ)
    (hQ : BaseDomain Q) (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : ‖W / (U * V)‖ < 1) :
    qPochhammerInfinity (W / V) Q *
        qPochhammerInfinity (W / U) Q =
      qGaussProductTailValue U V W Q := by
  have hleft :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (W / U) Q N *
            RNotes.Upstream.finiteQPoch (W / V) Q N *
            qGaussProductTailValue U V (W * Q ^ N) Q)
        atTop
        (𝓝
          (qPochhammerInfinity (W / U) Q *
            qPochhammerInfinity (W / V) Q)) := by
    simpa only [mul_one] using
      ((tendsto_finiteQPoch_atTop (W / U) Q hQ).mul
        (tendsto_finiteQPoch_atTop (W / V) Q hQ)).mul
        (tendsto_qGaussProductTailValue_parameter_qpow
          U V W Q hQ hz)
  have hconstant :
      Tendsto (fun _ : ℕ => qGaussProductTailValue U V W Q)
        atTop (𝓝 (qGaussProductTailValue U V W Q)) :=
    tendsto_const_nhds
  have hconstant' :
      Tendsto (fun _ : ℕ => qGaussProductTailValue U V W Q)
        atTop
        (𝓝
          (qPochhammerInfinity (W / U) Q *
            qPochhammerInfinity (W / V) Q)) :=
    hleft.congr' <| Eventually.of_forall fun N =>
      (qGaussProductTailValue_iterate U V W Q hQ hU hV hz N).symm
  have hvalue := tendsto_nhds_unique hconstant hconstant'
  simpa [mul_comm] using hvalue.symm

/-! ## The elementary Sears double series

The next summand records exactly what remains after q-Gauss is inserted in
one row of a `3phi2`.  Its factor `Q^(m*n)` is the only coupling between the
indices.  Since its norm is at most one, absolute convergence is controlled
by the independent geometric factors `z^m` and `b^n`; this is the analytic
reason the two q-Gauss summations may be performed in either order. -/

/-- The absolutely summable double-series kernel in the elementary proof of
Sears' second transformation. -/
noncomputable def searsDoubleTerm
    (a b c d e Q z : ℂ) (m n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch a Q m *
        RNotes.Upstream.finiteQPoch c Q m /
      RNotes.Upstream.finiteQPoch Q Q m * z ^ m) *
    (RNotes.Upstream.finiteQPoch (d / b) Q n *
          RNotes.Upstream.finiteQPoch (e / b) Q n /
        RNotes.Upstream.finiteQPoch Q Q n * b ^ n * Q ^ (m * n)) *
      qPochhammerInfinity ((d * e / b) * Q ^ (m + n)) Q

/-- Absolute summability of the Sears kernel.  Boundedness of the three
q-product coefficient sequences reduces the estimate to the product of two
geometric series. -/
theorem searsDouble_summable
    (a b c d e Q z : ℂ) (hQ : BaseDomain Q)
    (hz : ‖z‖ < 1) (hb : ‖b‖ < 1) :
    Summable (Function.uncurry (searsDoubleTerm a b c d e Q z)) := by
  let coefficientM : ℕ → ℂ := fun m =>
    RNotes.Upstream.finiteQPoch a Q m *
        RNotes.Upstream.finiteQPoch c Q m /
      RNotes.Upstream.finiteQPoch Q Q m
  let coefficientN : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch (d / b) Q n *
        RNotes.Upstream.finiteQPoch (e / b) Q n /
      RNotes.Upstream.finiteQPoch Q Q n
  let tail : ℕ → ℂ := fun k =>
    qPochhammerInfinity ((d * e / b) * Q ^ k) Q
  have hcoefficientM :
      Tendsto coefficientM atTop
        (𝓝 ((qPochhammerInfinity a Q * qPochhammerInfinity c Q) /
          qPochhammerInfinity Q Q)) := by
    exact
      ((tendsto_finiteQPoch_atTop a Q hQ).mul
        (tendsto_finiteQPoch_atTop c Q hQ)).div
        (tendsto_finiteQPoch_atTop Q Q hQ)
        (eulerPochhammerInfinity_ne_zero Q hQ)
  have hcoefficientN :
      Tendsto coefficientN atTop
        (𝓝 ((qPochhammerInfinity (d / b) Q *
            qPochhammerInfinity (e / b) Q) /
          qPochhammerInfinity Q Q)) := by
    exact
      ((tendsto_finiteQPoch_atTop (d / b) Q hQ).mul
        (tendsto_finiteQPoch_atTop (e / b) Q hQ)).div
        (tendsto_finiteQPoch_atTop Q Q hQ)
        (eulerPochhammerInfinity_ne_zero Q hQ)
  have htail : Tendsto tail atTop (𝓝 1) := by
    exact tendsto_qPochhammerInfinity_parameter_qpow (d * e / b) Q hQ
  obtain ⟨K, hKpos, hK⟩ :=
    (Metric.isBounded_range_of_tendsto coefficientM hcoefficientM).exists_pos_norm_le
  obtain ⟨L, hLpos, hL⟩ :=
    (Metric.isBounded_range_of_tendsto coefficientN hcoefficientN).exists_pos_norm_le
  obtain ⟨T, hT⟩ :=
    (Metric.isBounded_range_of_tendsto tail htail).exists_norm_le
  have hTnonneg : 0 ≤ T :=
    (norm_nonneg (tail 0)).trans (hT (tail 0) ⟨0, rfl⟩)
  have hzsum : Summable (fun m : ℕ => ‖z‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  have hbsum : Summable (fun n : ℕ => ‖b‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg b) hb
  have hgeom :
      Summable (fun p : ℕ × ℕ => ‖z‖ ^ p.1 * ‖b‖ ^ p.2) :=
    hzsum.mul_of_nonneg hbsum
      (fun _ => pow_nonneg (norm_nonneg z) _)
      (fun _ => pow_nonneg (norm_nonneg b) _)
  refine (hgeom.mul_left (K * L * T)).of_norm_bounded ?_
  rintro ⟨m, n⟩
  have hQpow : ‖Q‖ ^ (m * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  simp only [Function.uncurry_apply_pair, searsDoubleTerm,
    norm_mul, norm_pow]
  change
    ‖coefficientM m‖ * ‖z‖ ^ m *
          (‖coefficientN n‖ * ‖b‖ ^ n * ‖Q‖ ^ (m * n)) *
        ‖tail (m + n)‖ ≤
      K * L * T * (‖z‖ ^ m * ‖b‖ ^ n)
  calc
    ‖coefficientM m‖ * ‖z‖ ^ m *
          (‖coefficientN n‖ * ‖b‖ ^ n * ‖Q‖ ^ (m * n)) *
        ‖tail (m + n)‖ =
      (‖coefficientM m‖ * ‖coefficientN n‖ * ‖tail (m + n)‖) *
        (‖z‖ ^ m * ‖b‖ ^ n) * ‖Q‖ ^ (m * n) := by ring
    _ ≤ (K * L * T) * (‖z‖ ^ m * ‖b‖ ^ n) * 1 := by
      gcongr
      · exact hK _ ⟨m, rfl⟩
      · exact hL _ ⟨n, rfl⟩
      · exact hT _ ⟨m + n, rfl⟩
    _ = K * L * T * (‖z‖ ^ m * ‖b‖ ^ n) := by ring

/-- The product-tail q-Gauss summation used in each row of the Sears double
series:

```text
  (W/V,W/U;Q)_infinity
    = (W/(U*V);Q)_infinity
        * sum_n (U,V;Q)_n z^n/(Q;Q)_n (W*Q^n;Q)_infinity,
  z = W/(U*V).
```

Unlike the quotient form, it needs no finite admissibility assumption on
`W`.  The proof specializes the denominator-free Heine transformation and
then sums its remaining column by the q-binomial theorem. -/
theorem qGauss_productTail (U V W Q : ℂ)
    (hQ : BaseDomain Q) (hU : U ≠ 0) (hV : V ≠ 0)
    (hVnorm : ‖V‖ < 1) (hz : ‖W / (U * V)‖ < 1) :
    qPochhammerInfinity (W / V) Q *
        qPochhammerInfinity (W / U) Q =
      qPochhammerInfinity (W / (U * V)) Q *
        qGaussTailSeries U V W Q (W / (U * V)) := by
  let z : ℂ := W / (U * V)
  have hUz : U * z = W / V := by
    dsimp [z]
    field_simp [hU, hV]
  have hzV : z * V = W / U := by
    dsimp [z]
    field_simp [hU, hV]
  have hright :
      RNotes.PartII.Chapter01.StandardHeine.extendedRightSeries
          U V W Q z =
        qPochhammerInfinity (W / V) Q * qBinomialSeries z Q V := by
    rw [RNotes.PartII.Chapter01.StandardHeine.extendedRightSeries,
      qBinomialSeries,
      ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hsplit := qPochhammerInfinity_eq_finite_mul_shift
      (W / V) Q hQ n
    rw [RNotes.PartII.Chapter01.StandardHeine.extendedRightTerm,
      hUz, hsplit]
    unfold qBinomialTerm qBinomialCoefficient
    ring
  have hbinomial := qBinomialTheorem_crossMultiplied z Q V hQ hVnorm
  rw [hzV] at hbinomial
  have hheine :=
    RNotes.PartII.Chapter01.StandardHeine.transformation_extended
      U V W Q z hQ hVnorm hV (by simpa [z] using hz)
  rw [hright] at hheine
  change qPochhammerInfinity z Q * qGaussTailSeries U V W Q z =
    qPochhammerInfinity V Q *
      (qPochhammerInfinity (W / V) Q * qBinomialSeries z Q V) at hheine
  dsimp [z] at hheine ⊢
  calc
    qPochhammerInfinity (W / V) Q * qPochhammerInfinity (W / U) Q =
        qPochhammerInfinity V Q *
          (qPochhammerInfinity (W / V) Q *
            qBinomialSeries (W / (U * V)) Q V) := by
              rw [← hbinomial]
              ring
    _ = qPochhammerInfinity (W / (U * V)) Q *
          qGaussTailSeries U V W Q (W / (U * V)) := hheine.symm

/-- A denominator-free `3phi2` term.  Each lower q-Pochhammer product is
represented by its infinite tail, so no temporary finite quotient occurs. -/
noncomputable def threePhiTwoTailTerm
    (A B C D E Q z : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch A Q n *
      RNotes.Upstream.finiteQPoch B Q n *
      RNotes.Upstream.finiteQPoch C Q n /
    RNotes.Upstream.finiteQPoch Q Q n * z ^ n *
    qPochhammerInfinity (D * Q ^ n) Q *
    qPochhammerInfinity (E * Q ^ n) Q

/-- The denominator-free, product-tail form of `3phi2`. -/
noncomputable def threePhiTwoTail
    (A B C D E Q z : ℂ) : ℂ :=
  ∑' n : ℕ, threePhiTwoTailTerm A B C D E Q z n

/-!
The product-tail presentation is useful even when the two lower parameters
are temporary boundary parameters.  Its coefficient and the two shifted
tails are bounded sequences, so a strict geometric argument gives absolute
summability without any finite-denominator admissibility assumptions on
`D` or `E`.
-/

/-- A denominator-free `3phi2` tail is summable whenever its series argument
lies in the open unit disk. -/
theorem threePhiTwoTail_summable
    (A B C D E Q z : ℂ) (hQ : BaseDomain Q) (hz : ‖z‖ < 1) :
    Summable (threePhiTwoTailTerm A B C D E Q z) := by
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch A Q n *
        RNotes.Upstream.finiteQPoch B Q n *
        RNotes.Upstream.finiteQPoch C Q n /
      RNotes.Upstream.finiteQPoch Q Q n
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity A Q * qPochhammerInfinity B Q *
              qPochhammerInfinity C Q) /
            qPochhammerInfinity Q Q)) := by
    apply
      (((tendsto_finiteQPoch_atTop A Q hQ).mul
          (tendsto_finiteQPoch_atTop B Q hQ)).mul
        (tendsto_finiteQPoch_atTop C Q hQ)).div
      (tendsto_finiteQPoch_atTop Q Q hQ)
      (eulerPochhammerInfinity_ne_zero Q hQ)
  have htailD :
      Tendsto (fun n : ℕ => qPochhammerInfinity (D * Q ^ n) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow D Q hQ
  have htailE :
      Tendsto (fun n : ℕ => qPochhammerInfinity (E * Q ^ n) Q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow E Q hQ
  obtain ⟨K, hK⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_norm_le
  obtain ⟨L, hL⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => qPochhammerInfinity (D * Q ^ n) Q) htailD).exists_norm_le
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => qPochhammerInfinity (E * Q ^ n) Q) htailE).exists_norm_le
  have hK0 : 0 ≤ K :=
    (norm_nonneg (coefficient 0)).trans (hK _ ⟨0, rfl⟩)
  have hL0 : 0 ≤ L :=
    (norm_nonneg (qPochhammerInfinity D Q)).trans
      (hL _ ⟨0, by simp⟩)
  have hM0 : 0 ≤ M :=
    (norm_nonneg (qPochhammerInfinity E Q)).trans
      (hM _ ⟨0, by simp⟩)
  have hmajor : Summable (fun n : ℕ => (K * L * M) * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (K * L * M)
  refine hmajor.of_norm_bounded ?_
  intro n
  change ‖coefficient n * z ^ n *
      qPochhammerInfinity (D * Q ^ n) Q *
      qPochhammerInfinity (E * Q ^ n) Q‖ ≤
    (K * L * M) * ‖z‖ ^ n
  simp only [norm_mul, norm_pow]
  calc
    ‖coefficient n‖ * ‖z‖ ^ n *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity (E * Q ^ n) Q‖ =
        (‖coefficient n‖ *
          ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
          ‖qPochhammerInfinity (E * Q ^ n) Q‖) * ‖z‖ ^ n := by
            ring
    _ ≤ (K * L * M) * ‖z‖ ^ n := by
      have hfirst :
          ‖coefficient n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖ ≤ K * L := by
        exact mul_le_mul (hK _ ⟨n, rfl⟩)
          (hL _ ⟨n, rfl⟩) (norm_nonneg _) hK0
      have hproduct :
          ‖coefficient n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
              ‖qPochhammerInfinity (E * Q ^ n) Q‖ ≤ K * L * M := by
        calc
          _ ≤ (K * L) * ‖qPochhammerInfinity (E * Q ^ n) Q‖ :=
            mul_le_mul_of_nonneg_right hfirst (norm_nonneg _)
          _ ≤ (K * L) * M :=
            mul_le_mul_of_nonneg_left (hM _ ⟨n, rfl⟩)
              (mul_nonneg hK0 hL0)
          _ = K * L * M := by ring
      exact mul_le_mul_of_nonneg_right hproduct
        (pow_nonneg (norm_nonneg z) n)

/-- On the regular locus of the two lower parameters, the product-tail series
is exactly the ordinary `3phi2` multiplied by its two infinite denominator
products. -/
theorem threePhiTwoTail_eq_products_mul
    (A B C D E Q z : ℂ) (hQ : BaseDomain Q)
    (hD : DenominatorAdmissible D Q)
    (hE : DenominatorAdmissible E Q) :
    threePhiTwoTail A B C D E Q z =
      qPochhammerInfinity D Q * qPochhammerInfinity E Q *
        threePhiTwo A B C D E Q z := by
  rw [threePhiTwoTail, threePhiTwo, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hDsplit := qPochhammerInfinity_eq_finite_mul_shift D Q hQ n
  have hEsplit := qPochhammerInfinity_eq_finite_mul_shift E Q hQ n
  have hEuler := finiteEulerPochhammer_ne_zero Q hQ n
  have hDn := hD n
  have hEn := hE n
  rw [threePhiTwoTailTerm, threePhiTwoTerm, hDsplit, hEsplit]
  field_simp [hEuler, hDn, hEn]

/-- Summing one row of the Sears kernel reconstructs the two lower tails of
the original `3phi2`.  The finite prefix `(b;Q)_m` joins the q-Gauss tail
`(b Q^m;Q)_infinity` to form the constant product `(b;Q)_infinity`. -/
theorem searsDouble_row
    (a b c d e Q z : ℂ) (m : ℕ) (hQ : BaseDomain Q)
    (hb0 : b ≠ 0) (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hb : ‖b‖ < 1) :
    qPochhammerInfinity z Q *
        threePhiTwoTailTerm a b c d e Q z m =
      qPochhammerInfinity b Q * qPochhammerInfinity z Q *
        ∑' n : ℕ, searsDoubleTerm a b c d e Q z m n := by
  have hU : d / b ≠ 0 := div_ne_zero hd0 hb0
  have hV : e / b ≠ 0 := div_ne_zero he0 hb0
  have hWdivV :
      ((d * e / b) * Q ^ m) / (e / b) = d * Q ^ m := by
    field_simp [hb0, he0]
  have hWdivU :
      ((d * e / b) * Q ^ m) / (d / b) = e * Q ^ m := by
    field_simp [hb0, hd0]
  have hratio :
      ((d * e / b) * Q ^ m) / ((d / b) * (e / b)) =
        b * Q ^ m := by
    field_simp [hb0, hd0, he0]
  have hratioNorm :
      ‖((d * e / b) * Q ^ m) / ((d / b) * (e / b))‖ < 1 := by
    rw [hratio, norm_mul, norm_pow]
    calc
      ‖b‖ * ‖Q‖ ^ m ≤ ‖b‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg Q) hQ.le
      _ = ‖b‖ := by ring
      _ < 1 := hb
  have hgauss := qGauss_productTail_general
    (d / b) (e / b) ((d * e / b) * Q ^ m) Q
      hQ hU hV hratioNorm
  rw [hWdivV, hWdivU, qGaussProductTailValue,
    qGaussTailSeries, hratio] at hgauss
  have hpower (n : ℕ) :
      (b * Q ^ m) ^ n = b ^ n * Q ^ (m * n) := by
    rw [mul_pow, ← pow_mul]
  have htailParameter (n : ℕ) :
      (d * e / b) * Q ^ m * Q ^ n =
        (d * e / b) * Q ^ (m + n) := by
    rw [pow_add]
    ring
  simp_rw [qGaussTailTerm, hpower, htailParameter] at hgauss
  have hbsplit := qPochhammerInfinity_eq_finite_mul_shift b Q hQ m
  have hbsplit' :
      qPochhammerInfinity b Q =
        RNotes.Upstream.finiteQPoch b Q m *
          qPochhammerInfinity (b * Q ^ m) Q := by
    simpa using hbsplit
  rw [threePhiTwoTailTerm]
  calc
    qPochhammerInfinity z Q *
          (RNotes.Upstream.finiteQPoch a Q m *
                RNotes.Upstream.finiteQPoch b Q m *
                RNotes.Upstream.finiteQPoch c Q m /
              RNotes.Upstream.finiteQPoch Q Q m * z ^ m *
            qPochhammerInfinity (d * Q ^ m) Q *
              qPochhammerInfinity (e * Q ^ m) Q) =
        qPochhammerInfinity z Q *
          (RNotes.Upstream.finiteQPoch a Q m *
                RNotes.Upstream.finiteQPoch b Q m *
                RNotes.Upstream.finiteQPoch c Q m /
              RNotes.Upstream.finiteQPoch Q Q m * z ^ m) *
            (qPochhammerInfinity (d * Q ^ m) Q *
              qPochhammerInfinity (e * Q ^ m) Q) := by ring
    _ = qPochhammerInfinity z Q *
          (RNotes.Upstream.finiteQPoch a Q m *
                RNotes.Upstream.finiteQPoch b Q m *
                RNotes.Upstream.finiteQPoch c Q m /
              RNotes.Upstream.finiteQPoch Q Q m * z ^ m) *
            (qPochhammerInfinity (b * Q ^ m) Q *
              ∑' n : ℕ,
                RNotes.Upstream.finiteQPoch (d / b) Q n *
                    RNotes.Upstream.finiteQPoch (e / b) Q n /
                  RNotes.Upstream.finiteQPoch Q Q n *
                    (b ^ n * Q ^ (m * n)) *
                  qPochhammerInfinity ((d * e / b) * Q ^ (m + n)) Q) := by
        rw [hgauss]
    _ = RNotes.Upstream.finiteQPoch b Q m *
          qPochhammerInfinity (b * Q ^ m) Q *
          qPochhammerInfinity z Q *
            ∑' n : ℕ, searsDoubleTerm a b c d e Q z m n := by
      simp only [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [searsDoubleTerm]
      ring
    _ = qPochhammerInfinity b Q * qPochhammerInfinity z Q *
          ∑' n : ℕ, searsDoubleTerm a b c d e Q z m n := by
      rw [hbsplit']

/-- Summing one column of the Sears kernel gives the two lower tails of the
transformed `3phi2`.  Here the finite prefix `(z;Q)_n` joins the q-Gauss tail
`(z Q^n;Q)_infinity`; this is why the balancing argument itself becomes an
upper parameter after the interchange. -/
theorem searsDouble_column
    (a b c d e Q z : ℂ) (n : ℕ) (hQ : BaseDomain Q)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hzrel : z = d * e / (a * b * c)) (hz : ‖z‖ < 1) :
    qPochhammerInfinity z Q *
        ∑' m : ℕ, searsDoubleTerm a b c d e Q z m n =
      threePhiTwoTailTerm
        (d / b) (e / b) z (d * e / (a * b)) (d * e / (b * c)) Q b n := by
  have hWdivC :
      ((d * e / b) * Q ^ n) / c =
        (d * e / (b * c)) * Q ^ n := by
    field_simp [hb0, hc0]
  have hWdivA :
      ((d * e / b) * Q ^ n) / a =
        (d * e / (a * b)) * Q ^ n := by
    field_simp [ha0, hb0]
  have hratio :
      ((d * e / b) * Q ^ n) / (a * c) = z * Q ^ n := by
    rw [hzrel]
    field_simp [ha0, hb0, hc0]
  have hratioNorm :
      ‖((d * e / b) * Q ^ n) / (a * c)‖ < 1 := by
    rw [hratio, norm_mul, norm_pow]
    calc
      ‖z‖ * ‖Q‖ ^ n ≤ ‖z‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg Q) hQ.le
      _ = ‖z‖ := by ring
      _ < 1 := hz
  have hgauss := qGauss_productTail_general
    a c ((d * e / b) * Q ^ n) Q hQ ha0 hc0 hratioNorm
  rw [hWdivC, hWdivA, qGaussProductTailValue,
    qGaussTailSeries, hratio] at hgauss
  have hpower (m : ℕ) :
      (z * Q ^ n) ^ m = z ^ m * Q ^ (m * n) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm]
  have htailParameter (m : ℕ) :
      (d * e / b) * Q ^ n * Q ^ m =
        (d * e / b) * Q ^ (m + n) := by
    rw [pow_add]
    ring
  simp_rw [qGaussTailTerm, hpower, htailParameter] at hgauss
  have hzsplit := qPochhammerInfinity_eq_finite_mul_shift z Q hQ n
  have hzsplit' :
      qPochhammerInfinity z Q =
        RNotes.Upstream.finiteQPoch z Q n *
          qPochhammerInfinity (z * Q ^ n) Q := by
    simpa using hzsplit
  rw [hzsplit']
  calc
    RNotes.Upstream.finiteQPoch z Q n *
          qPochhammerInfinity (z * Q ^ n) Q *
            ∑' m : ℕ, searsDoubleTerm a b c d e Q z m n =
        (RNotes.Upstream.finiteQPoch (d / b) Q n *
              RNotes.Upstream.finiteQPoch (e / b) Q n *
              RNotes.Upstream.finiteQPoch z Q n /
            RNotes.Upstream.finiteQPoch Q Q n * b ^ n) *
          (qPochhammerInfinity (z * Q ^ n) Q *
            ∑' m : ℕ,
              RNotes.Upstream.finiteQPoch a Q m *
                    RNotes.Upstream.finiteQPoch c Q m /
                  RNotes.Upstream.finiteQPoch Q Q m *
                (z ^ m * Q ^ (m * n)) *
                qPochhammerInfinity ((d * e / b) * Q ^ (m + n)) Q) := by
      simp only [← tsum_mul_left]
      apply tsum_congr
      intro m
      rw [searsDoubleTerm]
      ring
    _ = (RNotes.Upstream.finiteQPoch (d / b) Q n *
              RNotes.Upstream.finiteQPoch (e / b) Q n *
              RNotes.Upstream.finiteQPoch z Q n /
            RNotes.Upstream.finiteQPoch Q Q n * b ^ n) *
          (qPochhammerInfinity (d * e / (b * c) * Q ^ n) Q *
            qPochhammerInfinity (d * e / (a * b) * Q ^ n) Q) := by
      rw [hgauss]
    _ = threePhiTwoTailTerm
          (d / b) (e / b) z (d * e / (a * b))
            (d * e / (b * c)) Q b n := by
      rw [threePhiTwoTailTerm]
      ring

/-- Sears' second `3phi2` transformation in denominator-free product-tail
form.  The proof is literally the Fubini interchange of `searsDoubleTerm`:
rows and columns are evaluated by the two preceding q-Gauss lemmas. -/
theorem searsSecond_tail
    (a b c d e Q z : ℂ) (hQ : BaseDomain Q)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hzrel : z = d * e / (a * b * c))
    (hz : ‖z‖ < 1) (hb : ‖b‖ < 1) :
    qPochhammerInfinity z Q *
        threePhiTwoTail a b c d e Q z =
      qPochhammerInfinity b Q *
        threePhiTwoTail
          (d / b) (e / b) z
          (d * e / (a * b)) (d * e / (b * c)) Q b := by
  have hdouble := searsDouble_summable a b c d e Q z hQ hz hb
  rw [threePhiTwoTail, threePhiTwoTail, ← tsum_mul_left]
  calc
    (∑' m : ℕ,
        qPochhammerInfinity z Q *
          threePhiTwoTailTerm a b c d e Q z m) =
        ∑' m : ℕ,
          qPochhammerInfinity b Q * qPochhammerInfinity z Q *
            ∑' n : ℕ, searsDoubleTerm a b c d e Q z m n := by
      apply tsum_congr
      intro m
      exact searsDouble_row a b c d e Q z m hQ hb0 hd0 he0 hb
    _ = qPochhammerInfinity b Q * qPochhammerInfinity z Q *
          ∑' m : ℕ, ∑' n : ℕ, searsDoubleTerm a b c d e Q z m n := by
      simp only [tsum_mul_left]
    _ = qPochhammerInfinity b Q * qPochhammerInfinity z Q *
          ∑' n : ℕ, ∑' m : ℕ, searsDoubleTerm a b c d e Q z m n := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity b Q *
          ∑' n : ℕ,
            qPochhammerInfinity z Q *
              ∑' m : ℕ, searsDoubleTerm a b c d e Q z m n := by
      rw [tsum_mul_left]
      ring
    _ = qPochhammerInfinity b Q *
          ∑' n : ℕ,
            threePhiTwoTailTerm
              (d / b) (e / b) z
              (d * e / (a * b)) (d * e / (b * c)) Q b n := by
      congr 1
      apply tsum_congr
      intro n
      exact searsDouble_column a b c d e Q z n hQ
        ha0 hb0 hc0 hzrel hz

/-- The product-tail form of the analytic Sears--Thomae transformation used
for equation (2.1.1).  It follows by applying `searsSecond_tail` twice with
the same distinguished upper parameter `A`; both transformed series are the
same after permuting upper parameters and the two lower tails.  The hypothesis
`‖A‖ < 1` records the convergence requirement of that second evaluation. -/
theorem searsThomae_tail
    (A B C D E Q z : ℂ) (hQ : BaseDomain Q)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0)
    (hzrel : z = D * E / (A * B * C))
    (hz : ‖z‖ < 1) (hA : ‖A‖ < 1) (hEA : ‖E / A‖ < 1) :
    qPochhammerInfinity z Q *
        threePhiTwoTail A B C D E Q z =
      qPochhammerInfinity (E / A) Q *
        threePhiTwoTail
          A (D / B) (D / C) D (D * E / (B * C)) Q (E / A) := by
  have hBA : z = D * E / (B * A * C) := by
    rw [hzrel]
    congr 2
    ring
  have hDB0 : D / B ≠ 0 := div_ne_zero hD0 hB0
  have hDC0 : D / C ≠ 0 := div_ne_zero hD0 hC0
  have hDEBC0 : D * E / (B * C) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero hD0 hE0) (mul_ne_zero hB0 hC0)
  have hsecondBalance :
      E / A =
        D * (D * E / (B * C)) / ((D / B) * A * (D / C)) := by
    field_simp [hA0, hB0, hC0, hD0]
  have hEAasZ : (D * E / (B * C)) / A = z := by
    rw [hzrel]
    field_simp [hA0, hB0, hC0]
  have hLowerAC :
      D * (D * E / (B * C)) / ((D / B) * A) =
        D * E / (A * C) := by
    field_simp [hA0, hB0, hC0, hD0]
  have hLowerAB :
      D * (D * E / (B * C)) / (A * (D / C)) =
        D * E / (A * B) := by
    field_simp [hA0, hB0, hC0, hD0]
  have hfirst := searsSecond_tail
    B A C D E Q z hQ hB0 hA0 hC0 hD0 hE0 hBA hz hA
  have hsecond := searsSecond_tail
    (D / B) A (D / C) D (D * E / (B * C)) Q (E / A)
      hQ hDB0 hA0 hDC0 hD0 hDEBC0 hsecondBalance hEA hA
  rw [hEAasZ, hLowerAC, hLowerAB] at hsecond
  have hOriginalSwap :
      threePhiTwoTail A B C D E Q z =
        threePhiTwoTail B A C D E Q z := by
    rw [threePhiTwoTail, threePhiTwoTail]
    apply tsum_congr
    intro n
    rw [threePhiTwoTailTerm, threePhiTwoTailTerm]
    ring
  have hTargetSwap :
      threePhiTwoTail
          (D / B) A (D / C) D (D * E / (B * C)) Q (E / A) =
        threePhiTwoTail
          A (D / B) (D / C) D (D * E / (B * C)) Q (E / A) := by
    rw [threePhiTwoTail, threePhiTwoTail]
    apply tsum_congr
    intro n
    rw [threePhiTwoTailTerm, threePhiTwoTailTerm]
    ring
  have hIntermediate :
      threePhiTwoTail
          (D / A) (E / A) z (D * E / (B * A)) (D * E / (A * C)) Q A =
        threePhiTwoTail
          (D / A) z (E / A) (D * E / (A * C)) (D * E / (A * B)) Q A := by
    rw [threePhiTwoTail, threePhiTwoTail]
    apply tsum_congr
    intro n
    rw [threePhiTwoTailTerm, threePhiTwoTailTerm]
    have hBAprod : D * E / (B * A) = D * E / (A * B) := by
      rw [mul_comm B A]
    rw [hBAprod]
    ring
  calc
    qPochhammerInfinity z Q * threePhiTwoTail A B C D E Q z =
        qPochhammerInfinity z Q * threePhiTwoTail B A C D E Q z := by
      rw [hOriginalSwap]
    _ = qPochhammerInfinity A Q *
          threePhiTwoTail
            (D / A) (E / A) z
            (D * E / (B * A)) (D * E / (A * C)) Q A := hfirst
    _ = qPochhammerInfinity A Q *
          threePhiTwoTail
            (D / A) z (E / A)
            (D * E / (A * C)) (D * E / (A * B)) Q A := by
      rw [hIntermediate]
    _ = qPochhammerInfinity (E / A) Q *
          threePhiTwoTail
            (D / B) A (D / C) D (D * E / (B * C)) Q (E / A) :=
      hsecond.symm
    _ = qPochhammerInfinity (E / A) Q *
          threePhiTwoTail
            A (D / B) (D / C) D (D * E / (B * C)) Q (E / A) := by
      rw [hTargetSwap]

/-- The analytic version of equation (2.1.1) needed for Entry 2.2.1, in
ordinary `3phi2` notation with all analytic denominators cleared.  The
proof-route hypothesis `‖A‖ < 1` permits the second double-series evaluation;
it follows from the chapter base condition after the entry specialization
`A = q^2`.  The only cancellation made in passing from the tail identity is
the nonzero common product `(D;Q)_infinity`, justified by finite denominator
admissibility. -/
theorem searsThomae_crossMultiplied
    (A B C D E Q z : ℂ) (hQ : BaseDomain Q)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0)
    (hzrel : z = D * E / (A * B * C))
    (hz : ‖z‖ < 1) (hA : ‖A‖ < 1) (hEA : ‖E / A‖ < 1)
    (hD : DenominatorAdmissible D Q)
    (hE : DenominatorAdmissible E Q)
    (hDEBC : DenominatorAdmissible (D * E / (B * C)) Q) :
    qPochhammerInfinity E Q * qPochhammerInfinity z Q *
        threePhiTwo A B C D E Q z =
      qPochhammerInfinity (E / A) Q *
        qPochhammerInfinity (D * E / (B * C)) Q *
        threePhiTwo
          A (D / B) (D / C) D (D * E / (B * C)) Q (E / A) := by
  have htail := searsThomae_tail A B C D E Q z hQ
    hA0 hB0 hC0 hD0 hE0 hzrel hz hA hEA
  rw [threePhiTwoTail_eq_products_mul A B C D E Q z hQ hD hE,
    threePhiTwoTail_eq_products_mul
      A (D / B) (D / C) D (D * E / (B * C)) Q (E / A)
      hQ hD hDEBC] at htail
  have hDinf : qPochhammerInfinity D Q ≠ 0 :=
    infinitePochhammer_ne_zero D Q hQ hD
  apply mul_left_cancel₀ hDinf
  calc
    qPochhammerInfinity D Q *
          (qPochhammerInfinity E Q * qPochhammerInfinity z Q *
            threePhiTwo A B C D E Q z) =
        qPochhammerInfinity z Q *
          (qPochhammerInfinity D Q * qPochhammerInfinity E Q *
            threePhiTwo A B C D E Q z) := by ring
    _ = qPochhammerInfinity (E / A) Q *
          (qPochhammerInfinity D Q *
            qPochhammerInfinity (D * E / (B * C)) Q *
            threePhiTwo
              A (D / B) (D / C) D (D * E / (B * C)) Q (E / A)) := htail
    _ = qPochhammerInfinity D Q *
          (qPochhammerInfinity (E / A) Q *
            qPochhammerInfinity (D * E / (B * C)) Q *
            threePhiTwo
              A (D / B) (D / C) D (D * E / (B * C)) Q (E / A)) := by ring

/-- Splitting a finite q-Pochhammer product into its even and odd indexed
factors.  This is the algebraic bridge from the base-`q^2` specialization of
Sears--Thomae to the length-`2*n` products printed in Entry 2.2.1. -/
theorem finitePochhammer_even_odd (x q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x q (2 * n) =
      RNotes.Upstream.finiteQPoch x (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (x * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ih,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have heven : q ^ (2 * n) = (q ^ 2) ^ n := by
        rw [← pow_mul]
      have hodd : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
        rw [pow_add, heven]
        ring
      rw [heven, hodd]
      ring

end RNotes.PartII.Chapter02.SearsThomae


