-- Prove2me | Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
-- name    : RNotes_PartII_Chapter03_RamanujanOnePsiOne
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:04.741456+00:00
-- url     : https://prove2.me/theorems/55e81573-8cb1-51d4-8955-e71eb048388b
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.RamanujanOnePsiOne
-- statement:
--   Support module `RNotes.PartII.Chapter03.RamanujanOnePsiOne` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.RamanujanOnePsiOne of the rnote repository at 10f18208.

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Ramanujan's analytic `1ψ1` summation

This file supplies the reusable bilateral summation needed in Part II,
Entry 3.3.1.  The proof is elementary in the q-series sense: multiply two
absolutely convergent q-binomial series, separate the lattice `ℕ × ℕ` by the
difference of its coordinates, and evaluate every fixed-difference row by
q-Gauss.  No analytic continuation or formal bilateral-index convention is
used.
-/

namespace RNotes.PartII.Chapter03.RamanujanOnePsiOne

open RNotes
open Filter
open scoped Topology

/-! ## Difference coordinates on the nonnegative lattice -/

/-- The lower triangle consists of pairs `(r,s)` with nonnegative difference
`r-s`.  It is the part of a Cauchy product that produces the nonnegative
indices of a bilateral series. -/
def lowerTriangle : Set (ℕ × ℕ) := {p | p.2 ≤ p.1}

/-- Difference coordinates `(r,s) ↦ (r-s,s)` identify the lower triangle
with `ℕ × ℕ`; the inverse sends `(n,k)` to `(n+k,k)`. -/
def lowerTriangleEquiv : {p : ℕ × ℕ // p ∈ lowerTriangle} ≃ ℕ × ℕ where
  toFun p := (p.1.1 - p.1.2, p.1.2)
  invFun nk := ⟨(nk.1 + nk.2, nk.2), by simp [lowerTriangle]⟩
  left_inv p := by
    apply Subtype.ext
    ext
    · exact Nat.sub_add_cancel p.2
    · rfl
  right_inv nk := by
    ext <;> simp

/-- Difference coordinates `(r,s) ↦ (s-r-1,r)` identify the strict upper
triangle with `ℕ × ℕ`; the extra `1` is the first negative bilateral index. -/
def upperTriangleEquiv : {p : ℕ × ℕ // p ∈ lowerTriangleᶜ} ≃ ℕ × ℕ where
  toFun p := (p.1.2 - p.1.1 - 1, p.1.1)
  invFun mk := ⟨(mk.2, mk.2 + mk.1 + 1), by
    simp [lowerTriangle]⟩
  left_inv p := by
    apply Subtype.ext
    have hpnot : ¬ p.1.2 ≤ p.1.1 := by
      exact p.2
    have hp : p.1.1 < p.1.2 := by omega
    ext <;> simp <;> omega
  right_inv mk := by
    ext <;> simp <;> omega

/-- An absolutely summable double series splits into its nonnegative and
negative coordinate differences.  This is the analytic reindexing behind
the bilateral notation in `1ψ1`. -/
theorem tsum_split_by_difference (F : ℕ × ℕ → ℂ) (hF : Summable F) :
    (∑' p : ℕ × ℕ, F p) =
      (∑' n : ℕ, ∑' k : ℕ, F (n + k, k)) +
      (∑' m : ℕ, ∑' k : ℕ, F (k, k + m + 1)) := by
  have hlower :
      (∑' p : {p : ℕ × ℕ // p ∈ lowerTriangle}, F p.1) =
        ∑' nk : ℕ × ℕ, F (nk.1 + nk.2, nk.2) := by
    simpa [lowerTriangleEquiv] using
      (lowerTriangleEquiv.symm.tsum_eq
        (fun p : {p : ℕ × ℕ // p ∈ lowerTriangle} => F p.1)).symm
  have hupper :
      (∑' p : {p : ℕ × ℕ // p ∈ lowerTriangleᶜ}, F p.1) =
        ∑' mk : ℕ × ℕ, F (mk.2, mk.2 + mk.1 + 1) := by
    simpa [upperTriangleEquiv] using
      (upperTriangleEquiv.symm.tsum_eq
        (fun p : {p : ℕ × ℕ // p ∈ lowerTriangleᶜ} => F p.1)).symm
  have hlowerSummable :
      Summable (fun nk : ℕ × ℕ => F (nk.1 + nk.2, nk.2)) := by
    simpa [Function.comp_def, lowerTriangleEquiv] using
      (lowerTriangleEquiv.symm.summable_iff.mpr
        (hF.subtype lowerTriangle))
  have hupperSummable :
      Summable (fun mk : ℕ × ℕ => F (mk.2, mk.2 + mk.1 + 1)) := by
    simpa [Function.comp_def, upperTriangleEquiv] using
      (upperTriangleEquiv.symm.summable_iff.mpr
        (hF.subtype lowerTriangleᶜ))
  rw [← hF.tsum_subtype_add_tsum_subtype_compl lowerTriangle, hlower, hupper]
  rw [hlowerSummable.tsum_prod]
  rw [hupperSummable.tsum_prod]

/-! ## The two unilateral halves of `1ψ1` -/

/-- The coefficient of bilateral index `n ≥ 0`, written without negative
finite q-Pochhammer indices. -/
noncomputable def positiveTerm (A B Q z : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch A Q n / Upstream.finiteQPoch B Q n * z ^ n

/-- The coefficient of bilateral index `-(m+1)`.  The standard negative-index
conversion replaces negative powers and negative q-Pochhammer indices by the
finite products `(Q/B;Q)_(m+1)` and `(Q/A;Q)_(m+1)`. -/
noncomputable def negativeTerm (A B Q z : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (Q / B) Q (m + 1) /
      Upstream.finiteQPoch (Q / A) Q (m + 1) *
    (B / (A * z)) ^ (m + 1)

/-- The nonnegative half of Ramanujan's bilateral series. -/
noncomputable def positiveSeries (A B Q z : ℂ) : ℂ :=
  ∑' n : ℕ, positiveTerm A B Q z n

/-- The strictly negative half of Ramanujan's bilateral series, enumerated
by `-(m+1)` for `m : ℕ`. -/
noncomputable def negativeSeries (A B Q z : ℂ) : ℂ :=
  ∑' m : ℕ, negativeTerm A B Q z m

/-- The product prefactor independent of the two q-binomial expansions.  Its
role is to turn the q-Gauss value of each fixed-difference row into one
bilateral coefficient. -/
noncomputable def gaussPrefactor (A B Q : ℂ) : ℂ :=
  qPochhammerInfinity Q Q * qPochhammerInfinity (B / A) Q /
    (qPochhammerInfinity B Q * qPochhammerInfinity (Q / A) Q)

/-- The product side of Ramanujan's `1ψ1` summation.  The four factors coming
from q-Gauss and the two q-binomial theorems are displayed symmetrically. -/
noncomputable def productValue (A B Q z : ℂ) : ℂ :=
  qPochhammerInfinity Q Q * qPochhammerInfinity (B / A) Q *
      qPochhammerInfinity (A * z) Q *
      qPochhammerInfinity (Q / (A * z)) Q /
    (qPochhammerInfinity B Q * qPochhammerInfinity (Q / A) Q *
      qPochhammerInfinity z Q *
      qPochhammerInfinity (B / (A * z)) Q)

/-- Analytic and algebraic hypotheses for the elementary double-series
proof.  The two norm inequalities are exactly the annulus
`‖B/A‖ < ‖z‖ < 1`, written as `‖B/(A*z)‖ < 1`; nonzero parameters make the
ordinary quotient notation faithful. -/
def Domain (A B Q z : ℂ) : Prop :=
  ‖Q‖ < 1 ∧ ‖z‖ < 1 ∧ ‖B / (A * z)‖ < 1 ∧
    A ≠ 0 ∧ B ≠ 0 ∧ Q ≠ 0 ∧ z ≠ 0

/-- Regularity of the two q-Pochhammer denominator families not forced by
the annulus condition. -/
def DenominatorAdmissible (A B Q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch B Q n ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (Q / A) Q n ≠ 0)

/-- The nonnegative half of `1ψ1` converges absolutely on the annulus.  The
finite q-Pochhammer quotient tends to the corresponding quotient of infinite
products and is therefore bounded; the remaining factor is geometric in
`z`. -/
theorem positiveTerm_summable {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) :
    Summable (positiveTerm A B Q z) := by
  have hBinf : qPochhammerInfinity B Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch B Q h.1 hden.1
  have hcoefficient :
      Tendsto
        (fun r : ℕ => Upstream.finiteQPoch A Q r /
          Upstream.finiteQPoch B Q r)
        atTop
        (𝓝 (qPochhammerInfinity A Q / qPochhammerInfinity B Q)) :=
    (tendsto_finiteQPoch_atTop A Q h.1).div
      (tendsto_finiteQPoch_atTop B Q h.1) hBinf
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hcoefficient).exists_norm_le
  have hgeom : Summable (fun r : ℕ => C * ‖z‖ ^ r) :=
    (summable_geometric_of_lt_one (norm_nonneg z) h.2.1).mul_left C
  refine hgeom.of_norm_bounded ?_
  intro r
  rw [positiveTerm, norm_mul, norm_div, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa [norm_div] using hC _ ⟨r, rfl⟩)
    (pow_nonneg (norm_nonneg z) r)

/-- The negative half of `1ψ1` converges absolutely by the same bounded-
coefficient argument, now with geometric ratio `B/(A*z)`. -/
theorem negativeTerm_summable {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) :
    Summable (negativeTerm A B Q z) := by
  have hQAinf : qPochhammerInfinity (Q / A) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q / A) Q h.1 hden.2
  have hcoefficient :
      Tendsto
        (fun r : ℕ => Upstream.finiteQPoch (Q / B) Q (r + 1) /
          Upstream.finiteQPoch (Q / A) Q (r + 1))
        atTop
        (𝓝 (qPochhammerInfinity (Q / B) Q /
          qPochhammerInfinity (Q / A) Q)) := by
    exact ((tendsto_finiteQPoch_atTop (Q / B) Q h.1).div
      (tendsto_finiteQPoch_atTop (Q / A) Q h.1) hQAinf).comp
        (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hcoefficient).exists_norm_le
  have hgeom : Summable (fun r : ℕ => C * ‖B / (A * z)‖ ^ (r + 1)) := by
    exact ((summable_geometric_of_lt_one
      (norm_nonneg (B / (A * z))) h.2.2.1).mul_left C).comp_injective
        (fun _ _ hrs => by omega)
  refine hgeom.of_norm_bounded ?_
  intro r
  rw [negativeTerm, norm_mul, norm_div, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa [norm_div] using hC _ ⟨r, rfl⟩)
    (pow_nonneg (norm_nonneg (B / (A * z))) (r + 1))

/-- The annulus form of the domain implies the geometric ratio
`‖B/A‖ < 1` required by every q-Gauss row. -/
theorem norm_B_div_A_lt_one {A B Q z : ℂ} (h : Domain A B Q z) :
    ‖B / A‖ < 1 := by
  have hz0 := h.2.2.2.2.2.2
  have hfactor : B / A = (B / (A * z)) * z := by
    field_simp
  rw [hfactor, norm_mul]
  calc
    ‖B / (A * z)‖ * ‖z‖ < 1 * ‖z‖ :=
      mul_lt_mul_of_pos_right h.2.2.1 (norm_pos_iff.mpr hz0)
    _ = ‖z‖ := by ring
    _ < 1 := h.2.1

/-- Multiplying the two absolutely convergent q-binomial series gives a
double sum whose two triangular pieces are indexed by coordinate difference. -/
theorem qBinomial_product_split {A B Q z : ℂ} (h : Domain A B Q z) :
    qBinomialSeries A Q z *
        qBinomialSeries (Q / B) Q (B / (A * z)) =
      (∑' n : ℕ, ∑' k : ℕ,
        qBinomialTerm A Q z (n + k) *
          qBinomialTerm (Q / B) Q (B / (A * z)) k) +
      (∑' m : ℕ, ∑' k : ℕ,
        qBinomialTerm A Q z k *
          qBinomialTerm (Q / B) Q (B / (A * z)) (k + m + 1)) := by
  have hF := qBinomialSeries_norm_summable A Q z h.1 h.2.1
  have hG := qBinomialSeries_norm_summable
    (Q / B) Q (B / (A * z)) h.1 h.2.2.1
  have hpair := summable_mul_of_summable_norm hF hG
  rw [qBinomialSeries, qBinomialSeries]
  rw [tsum_mul_tsum_of_summable_norm hF hG]
  exact tsum_split_by_difference _ hpair

/-! ## Fixed-difference rows and q-Gauss -/

/-- The factor independent of the row variable `k` after writing the lower
triangle point as `(n+k,k)`. -/
noncomputable def positiveRowPrefactor (A Q z : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch A Q n / Upstream.finiteQPoch Q Q n * z ^ n

/-- Splitting the two shifted finite products converts a lower-triangle
Cauchy-product term into a q-Gauss summand with denominator parameter
`Q^(n+1)` and argument `B/A`. -/
theorem positive_pair_term_eq {A B Q z : ℂ} (h : Domain A B Q z)
    (n k : ℕ) :
    qBinomialTerm A Q z (n + k) *
        qBinomialTerm (Q / B) Q (B / (A * z)) k =
      positiveRowPrefactor A Q z n *
        Chapter01.QGauss.term (Q ^ (n + 1))
          (1 / (A * Q ^ n)) (B / Q) Q k := by
  have hA := h.2.2.2.1
  have hB := h.2.2.2.2.1
  have hQ := h.2.2.2.2.2.1
  have hQn := finiteEulerPochhammer_ne_zero Q h.1 n
  have hQk := finiteEulerPochhammer_ne_zero Q h.1 k
  have hQnk := finiteEulerPochhammer_ne_zero Q h.1 (n + k)
  have hQpow : ‖Q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) h.1 (Nat.succ_ne_zero n)
  have hshift := finiteQPoch_ne_zero_of_norm_lt_one
    (Q ^ (n + 1)) Q hQpow h.1 k
  have hshift' : Upstream.finiteQPoch (Q * Q ^ n) Q k ≠ 0 := by
    simpa [pow_succ'] using hshift
  have hshift'' : Upstream.finiteQPoch (Q ^ n * Q) Q k ≠ 0 := by
    simpa [pow_succ] using hshift
  rw [qBinomialTerm, qBinomialTerm, qBinomialCoefficient,
    qBinomialCoefficient, positiveRowPrefactor, Chapter01.QGauss.term,
    finiteQPoch_add A Q n k, finiteQPoch_add Q Q n k, pow_add]
  field_simp [hA, hB, hQ, hQn, hQk, hQnk, hshift]
  ring_nf
  simp only [inv_pow]
  field_simp [hshift', pow_ne_zero k hQ,
    pow_ne_zero (n * k) hQ, pow_ne_zero k h.2.2.2.2.2.2]

/-- The factor independent of `k` after a strict-upper-triangle point is
written as `(k,k+m+1)`. -/
noncomputable def negativeRowPrefactor (A B Q z : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (Q / B) Q (m + 1) /
      Upstream.finiteQPoch Q Q (m + 1) *
    (B / (A * z)) ^ (m + 1)

/-- Splitting at the negative-index length `m+1` converts a strict-upper
triangle term into q-Gauss with denominator `Q^(m+2)`. -/
theorem negative_pair_term_eq {A B Q z : ℂ} (h : Domain A B Q z)
    (m k : ℕ) :
    qBinomialTerm A Q z k *
        qBinomialTerm (Q / B) Q (B / (A * z)) (k + m + 1) =
      negativeRowPrefactor A B Q z m *
        Chapter01.QGauss.term (Q ^ (m + 2))
          (1 / A) (B / Q ^ (m + 2)) Q k := by
  have hA := h.2.2.2.1
  have hB := h.2.2.2.2.1
  have hQ := h.2.2.2.2.2.1
  have hz := h.2.2.2.2.2.2
  have hQk := finiteEulerPochhammer_ne_zero Q h.1 k
  have hQj := finiteEulerPochhammer_ne_zero Q h.1 (m + 1)
  have hQtotal := finiteEulerPochhammer_ne_zero Q h.1 (k + m + 1)
  have hQpow : ‖Q ^ (m + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) h.1 (by omega)
  have hshift := finiteQPoch_ne_zero_of_norm_lt_one
    (Q ^ (m + 2)) Q hQpow h.1 k
  have hshift' : Upstream.finiteQPoch (Q ^ 2 * Q ^ m) Q k ≠ 0 := by
    convert hshift using 1 <;> (try rfl) <;> ring
  rw [show k + m + 1 = (m + 1) + k by omega]
  rw [qBinomialTerm, qBinomialTerm, qBinomialCoefficient,
    qBinomialCoefficient, negativeRowPrefactor, Chapter01.QGauss.term,
    finiteQPoch_add (Q / B) Q (m + 1) k,
    finiteQPoch_add Q Q (m + 1) k, pow_add]
  field_simp [hA, hB, hQ, hz, hQk, hQj, hQtotal, hshift]
  ring_nf
  simp only [inv_pow]
  field_simp [hshift', pow_ne_zero k hz]

/-- q-Gauss evaluates the row with difference `n`; after multiplying by the
global prefactor and splitting the infinite `B`- and Euler-products at `n`,
the result is exactly the nonnegative bilateral coefficient. -/
theorem positive_row_gauss {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) (n : ℕ) :
    gaussPrefactor A B Q *
        (positiveRowPrefactor A Q z n *
          Chapter01.QGauss.series (Q ^ (n + 1))
            (1 / (A * Q ^ n)) (B / Q) Q) =
      positiveTerm A B Q z n := by
  have hA := h.2.2.2.1
  have hB := h.2.2.2.2.1
  have hQ := h.2.2.2.2.2.1
  have hBA := norm_B_div_A_lt_one h
  have hC : ‖Q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) h.1 (Nat.succ_ne_zero n)
  have harg :
      Q ^ (n + 1) * (1 / (A * Q ^ n)) * (B / Q) = B / A := by
    field_simp [hA, hQ]
    ring
  have hab :
      Q ^ (n + 1) * (1 / (A * Q ^ n)) = Q / A := by
    field_simp [hA, hQ]
    ring
  have hac : Q ^ (n + 1) * (B / Q) = B * Q ^ n := by
    field_simp [hQ]
    ring
  have hbc : (1 / (A * Q ^ n)) * (B / Q) ≠ 0 := by
    exact mul_ne_zero (one_div_ne_zero (mul_ne_zero hA (pow_ne_zero n hQ)))
      (div_ne_zero hB hQ)
  have hsource : Chapter01.QGauss.sourceDomain
      (Q ^ (n + 1)) (1 / (A * Q ^ n)) (B / Q) Q := by
    refine ⟨h.1, ?_, hbc⟩
    rw [harg]
    exact hBA
  have hdenC : Chapter01.QGauss.DenominatorAdmissible
      (Q ^ (n + 1)) Q := fun k =>
    finiteQPoch_ne_zero_of_norm_lt_one (Q ^ (n + 1)) Q hC h.1 k
  have hBAinf : qPochhammerInfinity (B / A) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (B / A) Q hBA h.1
  have hQAinf : qPochhammerInfinity (Q / A) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q / A) Q h.1 hden.2
  have hgauss := Chapter01.QGauss.regularLocus
    (Q ^ (n + 1)) (1 / (A * Q ^ n)) (B / Q) Q
    hsource hdenC (by rw [harg]; exact hBAinf)
    (by rw [hab]; exact hQAinf)
  have hvalue := hgauss.2.2
  change
    qPochhammerInfinity (Q ^ (n + 1) * (B / Q)) Q /
        qPochhammerInfinity
          (Q ^ (n + 1) * (1 / (A * Q ^ n)) * (B / Q)) Q =
      qPochhammerInfinity (Q ^ (n + 1)) Q /
          qPochhammerInfinity
            (Q ^ (n + 1) * (1 / (A * Q ^ n))) Q *
        Chapter01.QGauss.series (Q ^ (n + 1))
          (1 / (A * Q ^ n)) (B / Q) Q at hvalue
  rw [hac, harg, hab] at hvalue
  have hBinf : qPochhammerInfinity B Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch B Q h.1 hden.1
  have hQinf : qPochhammerInfinity Q Q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero Q h.1
  have hQninf : qPochhammerInfinity (Q ^ (n + 1)) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (Q ^ (n + 1)) Q hC h.1
  have hBQninf : qPochhammerInfinity (B * Q ^ n) Q ≠ 0 := by
    have hsplit := qPochhammerInfinity_eq_finite_mul_shift B Q h.1 n
    have hBn := hden.1 n
    apply right_ne_zero_of_mul
    rw [← hsplit]
    exact hBinf
  have hQn := finiteEulerPochhammer_ne_zero Q h.1 n
  have hBn := hden.1 n
  have hsplitB := qPochhammerInfinity_eq_finite_mul_shift B Q h.1 n
  have hsplitQ := qPochhammerInfinity_eq_finite_mul_shift Q Q h.1 n
  rw [show Q * Q ^ n = Q ^ (n + 1) by rw [pow_succ']] at hsplitQ
  field_simp [hBAinf, hQAinf, hQninf, hBQninf] at hvalue
  unfold gaussPrefactor positiveRowPrefactor positiveTerm
  rw [hsplitB, hsplitQ]
  field_simp [hBAinf, hQAinf, hBinf, hQinf, hQninf, hBQninf,
    hQn, hBn]
  ring_nf at hvalue ⊢
  linear_combination
    -(Upstream.finiteQPoch A Q n * z ^ n) * hvalue

/-- q-Gauss evaluates the row corresponding to bilateral index `-(m+1)`.
Splitting the Euler product and `(Q/A;Q)_∞` at `m+1` leaves precisely the
standard finite negative-index coefficient. -/
theorem negative_row_gauss {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) (m : ℕ) :
    gaussPrefactor A B Q *
        (negativeRowPrefactor A B Q z m *
          Chapter01.QGauss.series (Q ^ (m + 2))
            (1 / A) (B / Q ^ (m + 2)) Q) =
      negativeTerm A B Q z m := by
  have hA := h.2.2.2.1
  have hB := h.2.2.2.2.1
  have hQ := h.2.2.2.2.2.1
  have hBA := norm_B_div_A_lt_one h
  have hC : ‖Q ^ (m + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) h.1 (by omega)
  have harg :
      Q ^ (m + 2) * (1 / A) * (B / Q ^ (m + 2)) = B / A := by
    field_simp [hA, hB, hQ]
  have hab : Q ^ (m + 2) * (1 / A) = (Q / A) * Q ^ (m + 1) := by
    field_simp [hA]
    ring
  have hac : Q ^ (m + 2) * (B / Q ^ (m + 2)) = B := by
    field_simp [hB, hQ]
  have hbc : (1 / A) * (B / Q ^ (m + 2)) ≠ 0 := by
    exact mul_ne_zero (one_div_ne_zero hA)
      (div_ne_zero hB (pow_ne_zero (m + 2) hQ))
  have hsource : Chapter01.QGauss.sourceDomain
      (Q ^ (m + 2)) (1 / A) (B / Q ^ (m + 2)) Q := by
    refine ⟨h.1, ?_, hbc⟩
    rw [harg]
    exact hBA
  have hdenC : Chapter01.QGauss.DenominatorAdmissible
      (Q ^ (m + 2)) Q := fun k =>
    finiteQPoch_ne_zero_of_norm_lt_one (Q ^ (m + 2)) Q hC h.1 k
  have hBAinf : qPochhammerInfinity (B / A) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (B / A) Q hBA h.1
  have hQAinf : qPochhammerInfinity (Q / A) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q / A) Q h.1 hden.2
  have hQAshiftInf :
      qPochhammerInfinity ((Q / A) * Q ^ (m + 1)) Q ≠ 0 := by
    have hsplit := qPochhammerInfinity_eq_finite_mul_shift
      (Q / A) Q h.1 (m + 1)
    exact right_ne_zero_of_mul (hsplit ▸ hQAinf)
  have hgauss := Chapter01.QGauss.regularLocus
    (Q ^ (m + 2)) (1 / A) (B / Q ^ (m + 2)) Q
    hsource hdenC (by rw [harg]; exact hBAinf)
    (by rw [hab]; exact hQAshiftInf)
  have hvalue := hgauss.2.2
  change
    qPochhammerInfinity (Q ^ (m + 2) * (B / Q ^ (m + 2))) Q /
        qPochhammerInfinity
          (Q ^ (m + 2) * (1 / A) * (B / Q ^ (m + 2))) Q =
      qPochhammerInfinity (Q ^ (m + 2)) Q /
          qPochhammerInfinity (Q ^ (m + 2) * (1 / A)) Q *
        Chapter01.QGauss.series (Q ^ (m + 2))
          (1 / A) (B / Q ^ (m + 2)) Q at hvalue
  rw [hac, harg, hab] at hvalue
  have hBinf : qPochhammerInfinity B Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch B Q h.1 hden.1
  have hQinf : qPochhammerInfinity Q Q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero Q h.1
  have hCinf : qPochhammerInfinity (Q ^ (m + 2)) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (Q ^ (m + 2)) Q hC h.1
  have hQj := finiteEulerPochhammer_ne_zero Q h.1 (m + 1)
  have hQAj := hden.2 (m + 1)
  have hsplitQ := qPochhammerInfinity_eq_finite_mul_shift Q Q h.1 (m + 1)
  have hsplitQA := qPochhammerInfinity_eq_finite_mul_shift
    (Q / A) Q h.1 (m + 1)
  have hQshift : Q * Q ^ (m + 1) = Q ^ (m + 2) := by
    calc
      Q * Q ^ (m + 1) = Q ^ (m + 1 + 1) :=
        (pow_succ' Q (m + 1)).symm
      _ = Q ^ (m + 2) := by congr 1 <;> omega
  rw [hQshift] at hsplitQ
  have hQAshiftNormEq :
      Q ^ 2 * Q ^ m * A⁻¹ = (Q / A) * Q ^ (m + 1) := by
    field_simp [hA]
    ring
  have hQAshiftInfNorm :
      qPochhammerInfinity (Q ^ 2 * Q ^ m * A⁻¹) Q ≠ 0 := by
    rw [hQAshiftNormEq]
    exact hQAshiftInf
  have hDenParam :
      Q * Q ^ (m + 1) / A = (Q / A) * Q ^ (m + 1) := by
    field_simp [hA]
  have hDenInf :
      qPochhammerInfinity (Q * Q ^ (m + 1) / A) Q ≠ 0 := by
    rw [hDenParam]
    exact hQAshiftInf
  have hleft := (div_eq_iff hBAinf).mp hvalue
  have hvalueCleared :
      qPochhammerInfinity B Q *
          qPochhammerInfinity ((Q / A) * Q ^ (m + 1)) Q =
        qPochhammerInfinity (B / A) Q *
          qPochhammerInfinity (Q ^ (m + 2)) Q *
          Chapter01.QGauss.series (Q ^ (m + 2))
            (1 / A) (B / Q ^ (m + 2)) Q := by
    field_simp [hDenInf] at hleft
    rw [hDenParam] at hleft
    linear_combination hleft
  unfold gaussPrefactor negativeRowPrefactor negativeTerm
  rw [hsplitQ, hsplitQA]
  field_simp [hBAinf, hQAinf, hBinf, hQinf, hCinf, hQAshiftInf,
    hQAshiftInfNorm, hQj, hQAj]
  simp only [Nat.add_comm, div_eq_mul_inv, one_div, mul_comm, mul_left_comm,
    mul_assoc] at hvalueCleared ⊢
  ring_nf at hvalueCleared ⊢
  field_simp [hQAshiftInfNorm]
  simp only [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc]
  ring_nf
  rw [mul_comm B A⁻¹]
  try rw [show A⁻¹ * Q ^ 2 * Q ^ m = Q ^ 2 * Q ^ m * A⁻¹ by ring]
  linear_combination
    -(Upstream.finiteQPoch (Q * B⁻¹) Q (1 + m) *
      z⁻¹ * z⁻¹ ^ m) * hvalueCleared

/-! ## Reassembly of the bilateral sum -/

/-- The lower-triangle inner sum is the positive q-Gauss row. -/
theorem positive_inner_sum {A B Q z : ℂ} (h : Domain A B Q z)
    (n : ℕ) :
    (∑' k : ℕ,
        qBinomialTerm A Q z (n + k) *
          qBinomialTerm (Q / B) Q (B / (A * z)) k) =
      positiveRowPrefactor A Q z n *
        Chapter01.QGauss.series (Q ^ (n + 1))
          (1 / (A * Q ^ n)) (B / Q) Q := by
  rw [Chapter01.QGauss.series, ← tsum_mul_left]
  exact tsum_congr (positive_pair_term_eq h n)

/-- The strict-upper-triangle inner sum is the negative q-Gauss row. -/
theorem negative_inner_sum {A B Q z : ℂ} (h : Domain A B Q z)
    (m : ℕ) :
    (∑' k : ℕ,
        qBinomialTerm A Q z k *
          qBinomialTerm (Q / B) Q (B / (A * z)) (k + m + 1)) =
      negativeRowPrefactor A B Q z m *
        Chapter01.QGauss.series (Q ^ (m + 2))
          (1 / A) (B / Q ^ (m + 2)) Q := by
  rw [Chapter01.QGauss.series, ← tsum_mul_left]
  exact tsum_congr (negative_pair_term_eq h m)

/-- Summing all nonnegative-difference q-Gauss rows gives the nonnegative
half of `1ψ1`. -/
theorem positive_rows_sum {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) :
    gaussPrefactor A B Q *
        (∑' n : ℕ, ∑' k : ℕ,
          qBinomialTerm A Q z (n + k) *
            qBinomialTerm (Q / B) Q (B / (A * z)) k) =
      positiveSeries A B Q z := by
  rw [← tsum_mul_left]
  unfold positiveSeries
  apply tsum_congr
  intro n
  rw [positive_inner_sum h n]
  exact positive_row_gauss h hden n

/-- Summing all strictly negative-difference q-Gauss rows gives the negative
half of `1ψ1`. -/
theorem negative_rows_sum {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) :
    gaussPrefactor A B Q *
        (∑' m : ℕ, ∑' k : ℕ,
          qBinomialTerm A Q z k *
            qBinomialTerm (Q / B) Q (B / (A * z)) (k + m + 1)) =
      negativeSeries A B Q z := by
  rw [← tsum_mul_left]
  unfold negativeSeries
  apply tsum_congr
  intro m
  rw [negative_inner_sum h m]
  exact negative_row_gauss h hden m

/-- The q-binomial product, after multiplication by the q-Gauss prefactor,
is exactly Ramanujan's four-over-four infinite product. -/
theorem qBinomial_product_value {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) :
    gaussPrefactor A B Q *
        (qBinomialSeries A Q z *
          qBinomialSeries (Q / B) Q (B / (A * z))) =
      productValue A B Q z := by
  rw [qBinomialTheorem A Q z h.1 h.2.1]
  rw [qBinomialTheorem (Q / B) Q (B / (A * z)) h.1 h.2.2.1]
  have hparam : (Q / B) * (B / (A * z)) = Q / (A * z) := by
    field_simp [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2]
  rw [hparam]
  have hBA := norm_B_div_A_lt_one h
  have hBinf : qPochhammerInfinity B Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch B Q h.1 hden.1
  have hQAinf : qPochhammerInfinity (Q / A) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q / A) Q h.1 hden.2
  have hZinf : qPochhammerInfinity z Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one z Q h.2.1 h.1
  have hXinf : qPochhammerInfinity (B / (A * z)) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (B / (A * z)) Q h.2.2.1 h.1
  unfold gaussPrefactor productValue
  field_simp [hBinf, hQAinf, hZinf, hXinf]

/-- Ramanujan's `1ψ1` summation in two unilateral halves.  The proof uses
only absolute convergence, lattice-difference reindexing, the analytic
q-binomial theorem, and q-Gauss; in particular it avoids analytic
continuation. -/
theorem onePsiOne {A B Q z : ℂ} (h : Domain A B Q z)
    (hden : DenominatorAdmissible A B Q) :
    positiveSeries A B Q z + negativeSeries A B Q z =
      productValue A B Q z := by
  have hsplit := qBinomial_product_split h
  have hscaled := congrArg (fun x : ℂ => gaussPrefactor A B Q * x) hsplit
  try dsimp only at hscaled
  rw [mul_add, positive_rows_sum h hden, negative_rows_sum h hden] at hscaled
  rw [qBinomial_product_value h hden] at hscaled
  exact hscaled.symm

end RNotes.PartII.Chapter03.RamanujanOnePsiOne


