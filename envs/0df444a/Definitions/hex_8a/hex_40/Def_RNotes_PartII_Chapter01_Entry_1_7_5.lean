-- Prove2me | Definitions.hex_8a.hex_40.Def_RNotes_PartII_Chapter01_Entry_1_7_5
-- name    : RNotes_PartII_Chapter01_Entry_1_7_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:24:10.508215+00:00
-- url     : https://prove2.me/theorems/8a40fb95-752a-5a74-9146-4efc36a7f3a5
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_5
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_5 of the rnote repository at 163a232e.

import Definitions.hex_1f.hex_2a.Def_RNotes_PartII_Chapter01_Entry_1_7_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.5

Entry 1.7.5, notebook page 35, states

    sum n>=0 (-q^2;q^2)_n q^(n(n+1)/2) /
        ((q;q)_n (q;q^2)_(n+1)) = psi(-q^2) / phi(-q).

The book specializes the same `h = 2` Heine transformation used for Entry
1.7.4, now at `t = -q^2`.  Unlike the boundary value `t = -1` in the previous
entry, this parameter remains strictly inside the convergence disk whenever
`|q| < 1`.  We therefore reuse the denominator-free local parameter identity
from Entry 1.7.4 directly.  Multiplication by `(q;q^2)_infinity` turns the
printed finite denominator into the product tail in that identity.

The remaining simplification is elementary product algebra.  Gauss's product
for `psi`, already derived from Jacobi's product and explicit reindexing in
Entry 1.6.6, is specialized at `-q^2`; two even--odd splittings then reduce it
to `(q^2;q^2)_infinity (-q^4;q^4)_infinity`.  No limiting substitution or
analytic continuation is used here.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_5

open RNotes
open scoped Topology

/-- The chapter-wide convention on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.5. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))

/-- The series printed on the left of Entry 1.7.5. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.5 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    Entry_1_6_6.psi (-q ^ 2) / Entry_1_4_9.phiNeg q

/-- The product-tail form obtained before simplifying `psi` and `phi`. -/
noncomputable def productStatement (q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) * leftSeries q =
    qPochhammerInfinity (-q) q *
      qPochhammerInfinity (-q ^ 4) (q ^ 4)

/-! ## Source-domain audit -/

/-- The chapter disk makes every denominator in the printed identity
nonzero. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch q q n ≠ 0) ∧
      (∀ n : ℕ,
        RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0) ∧
      Entry_1_4_9.phiNeg q ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  refine ⟨finiteEulerPochhammer_ne_zero q hq, ?_, ?_⟩
  · intro n
    exact Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 (n + 1)
  · have hphi := Entry_1_4_9.phiNeg_mul_neg_product q hq
    have heuler := eulerPochhammerInfinity_ne_zero q hq
    intro hz
    rw [hz, zero_mul] at hphi
    exact heuler hphi.symm

/-! ## The interior Heine specialization -/

/-- Multiplication by `(q;q^2)_infinity` cancels the printed
`(q;q^2)_(n+1)` denominator and leaves the product tail occurring in the
`t=-q^2` specialization of Entry 1.7.4's local parameter identity. -/
theorem product_mul_leftTerm_eq_parameterTerm (q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftTerm q n =
      Entry_1_7_4.parameterTerm (-q ^ 2) q n := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 (n + 1)
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hodd := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 (n + 1)
  rw [hsplit]
  unfold leftTerm Entry_1_7_4.parameterTerm
  field_simp [hEuler, hodd]
  ring_nf

theorem product_mul_leftSeries_eq_parameterSeries (q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftSeries q =
      Entry_1_7_4.parameterSeries (-q ^ 2) q := by
  rw [leftSeries, Entry_1_7_4.parameterSeries, ← tsum_mul_left]
  exact tsum_congr fun n =>
    product_mul_leftTerm_eq_parameterTerm q n hq

/-- The source parameter `t=-q^2` lies in the open unit disk. -/
theorem specialization_norm_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖-q ^ 2‖ < 1 := by
  simpa using Heine.norm_sq_lt_one q hq

/-- The local parameter transformation from Entry 1.7.4 gives the exact
product-tail form needed here, with no boundary limit. -/
theorem productIdentity (q : ℂ) (hq : chapterDomain q) :
    productStatement q := by
  rw [productStatement,
    product_mul_leftSeries_eq_parameterSeries q hq]
  have hlocal := Entry_1_7_4.localParameterIdentity
    (-q ^ 2) q hq (specialization_norm_lt_one q hq)
  convert hlocal using 1 <;> (try rfl)
  all_goals ring_nf

/-! ## Elementary product simplification -/

/-- Gauss's product at `-q^2`, followed by even--odd splitting, gives the
product form of `psi(-q^2)` used in the book. -/
theorem psi_neg_sq_eq_product (q : ℂ) (hq : chapterDomain q) :
    Entry_1_6_6.psi (-q ^ 2) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
        qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hneg : ‖-q ^ 2‖ < 1 := by simpa using hq2
  have hpsi := Entry_1_6_6.psi_eq_gaussProduct (-q ^ 2) hneg
  have halt := qPochhammerInfinity_even_odd (q ^ 2) (-q ^ 2) hneg
  have heven := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  have hpsi' :
      Entry_1_6_6.psi (-q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) *
          qPochhammerInfinity (q ^ 2) (-q ^ 2) := by
    convert hpsi using 1 <;> (try rfl)
    all_goals ring_nf
  have halt' :
      qPochhammerInfinity (q ^ 2) (-q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
    convert halt using 1 <;> (try rfl)
    all_goals ring_nf
  have heven' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    convert heven using 1 <;> (try rfl)
    all_goals ring_nf
  calc
    Entry_1_6_6.psi (-q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) *
          qPochhammerInfinity (q ^ 2) (-q ^ 2) := hpsi'
    _ = qPochhammerInfinity (q ^ 4) (q ^ 4) *
          (qPochhammerInfinity (q ^ 2) (q ^ 4) *
            qPochhammerInfinity (-q ^ 4) (q ^ 4)) := by rw [halt']
    _ = (qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4)) *
            qPochhammerInfinity (-q ^ 4) (q ^ 4) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by rw [← heven']

/-- The two theta products reduce the product-tail identity to the exact
cross-multiplied quotient in Entry 1.7.5. -/
theorem theta_product_bridge (q : ℂ) (hq : chapterDomain q) :
    (qPochhammerInfinity (-q) q *
        qPochhammerInfinity (-q ^ 4) (q ^ 4)) *
        Entry_1_4_9.phiNeg q =
      qPochhammerInfinity q (q ^ 2) *
        Entry_1_6_6.psi (-q ^ 2) := by
  have hphi := Entry_1_4_9.phiNeg_mul_neg_product q hq
  have hpsi := psi_neg_sq_eq_product q hq
  have hsplit := qPochhammerInfinity_even_odd q q hq
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  rw [hpsi]
  calc
    (qPochhammerInfinity (-q) q *
          qPochhammerInfinity (-q ^ 4) (q ^ 4)) *
          Entry_1_4_9.phiNeg q =
        (Entry_1_4_9.phiNeg q * qPochhammerInfinity (-q) q) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by ring
    _ = qPochhammerInfinity q q *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by rw [hphi]
    _ = (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2)) *
            qPochhammerInfinity (-q ^ 4) (q ^ 4) := by rw [hsplit']
    _ = qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-q ^ 4) (q ^ 4)) := by ring

/-- This records the exact interior Heine specialization and the two product
formulas used to identify the source's `psi/phi` quotient. -/
theorem relationToHeineSpecialization (q : ℂ) (hq : chapterDomain q) :
    productStatement q ∧
      Entry_1_6_6.psi (-q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) ∧
      Entry_1_4_9.phiNeg q * qPochhammerInfinity (-q) q =
        qPochhammerInfinity q q :=
  ⟨productIdentity q hq, psi_neg_sq_eq_product q hq,
    Entry_1_4_9.phiNeg_mul_neg_product q hq⟩

/-- Entry 1.7.5 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hproduct := productIdentity q hq
  have hbridge := theta_product_bridge q hq
  have hden := sourceDenominators q hq
  have hoddProduct : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2)
      hq (Heine.norm_sq_lt_one q hq)
  have hcross :
      leftSeries q * Entry_1_4_9.phiNeg q =
        Entry_1_6_6.psi (-q ^ 2) := by
    apply mul_left_cancel₀ hoddProduct
    calc
      qPochhammerInfinity q (q ^ 2) *
            (leftSeries q * Entry_1_4_9.phiNeg q) =
          (qPochhammerInfinity q (q ^ 2) * leftSeries q) *
            Entry_1_4_9.phiNeg q := by ring
      _ = (qPochhammerInfinity (-q) q *
            qPochhammerInfinity (-q ^ 4) (q ^ 4)) *
              Entry_1_4_9.phiNeg q := by
        rw [productStatement] at hproduct
        rw [hproduct]
      _ = qPochhammerInfinity q (q ^ 2) *
            Entry_1_6_6.psi (-q ^ 2) := hbridge
  rw [statement]
  exact (eq_div_iff hden.2.2).2 hcross

end RNotes.PartII.Chapter01.Entry_1_7_5


