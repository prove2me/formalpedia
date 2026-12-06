-- Prove2me | Definitions.hex_39.hex_5b.Def_RNotes_PartII_Chapter05_Entry_5_3_2
-- name    : RNotes_PartII_Chapter05_Entry_5_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:09:57.242348+00:00
-- url     : https://prove2.me/theorems/395b818b-d764-5ec0-ba64-de6d8aba3cfa
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_2
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_2 of the rnote repository at 10f18208.

import Definitions.hex_40.hex_87.Def_RNotes_PartII_Chapter05_Entry_5_3_1
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.2

The source specializes Entry 5.3.1 at an imaginary parameter and then
replaces its nome by a square root.  The paired finite products give the
single numerator `(-q;q^2)_n`; Jacobi products identify the specialized
theta quotient with the printed quotient by `psi(-q)`.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_2

open RNotes

noncomputable section

/-- The disk printed for Entry 5.3.2. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left side of Entry 5.3.2. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch q q (2 * n)

noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- Entry 5.3.2 exactly as printed. -/
def statement (q : ℂ) : Prop :=
  sourceSeries q =
    ramanujanTheta (q ^ 2) (q ^ 4) /
      Chapter01.Entry_1_6_6.psi (-q)

/-- Ordinary nonvanishing of every denominator displayed by the source. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch q q (2 * n) ≠ 0) ∧
    Chapter01.Entry_1_6_6.psi (-q) ≠ 0

private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  have hnegq : ‖-q‖ < 1 := by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  constructor
  · exact fun n => finiteEulerPochhammer_ne_zero q hq (2 * n)
  · rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q) (by
        simpa [Chapter01.Entry_1_6_6.chapterDomain] using hnegq)]
    exact mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        ((-q) ^ 2) ((-q) ^ 2) (by simpa using hq2) (by simpa using hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-(-q)) (-q) (by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq ) hnegq)

/-- The residue-class product which occurs after pairing the imaginary
parameters in the specialized theta product. -/
theorem residueProductBridge (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity (q ^ 6) (q ^ 12) =
      qPochhammerInfinity (-q ^ 2) (q ^ 6) *
        qPochhammerInfinity (-q ^ 4) (q ^ 6) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one q hq 6 (by norm_num)
  have hrecip2 := Chapter01.Entry_1_5_3.reciprocalProduct (q ^ 2) (by
    simpa [Chapter01.Entry_1_5_3.chapterDomain] using hq2)
  have hrecip6 := Chapter01.Entry_1_5_3.reciprocalProduct (q ^ 6) (by
    simpa [Chapter01.Entry_1_5_3.chapterDomain] using hq6)
  have hsplit := Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three
    (-q ^ 2) (q ^ 2) hq2
  have hsplit' :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (-q ^ 2) (q ^ 6) *
          qPochhammerInfinity (-q ^ 4) (q ^ 6) *
            qPochhammerInfinity (-q ^ 6) (q ^ 6) := by
    convert hsplit using 1 <;> (try rfl) <;> ring
  have hneg6 : qPochhammerInfinity (-q ^ 6) (q ^ 6) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 6) (q ^ 6) (by simpa using hq6) hq6
  apply mul_left_cancel₀ hneg6
  rw [hsplit'] at hrecip2
  calc
    qPochhammerInfinity (-q ^ 6) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 12) = 1 := by
      convert hrecip6 using 1 <;> (try rfl) <;> ring
    _ = qPochhammerInfinity (-q ^ 6) (q ^ 6) *
          (qPochhammerInfinity (-q ^ 2) (q ^ 6) *
            qPochhammerInfinity (-q ^ 4) (q ^ 6) *
              qPochhammerInfinity (q ^ 2) (q ^ 4)) := by
      rw [← hrecip2]
      ring

/-- Jacobi's product turns the imaginary square-root specialization into
the theta numerator printed by the source, with one residual product. -/
theorem thetaProductBridge
    (q r : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) (hr : r ^ 2 = q) :
    ramanujanTheta (Complex.I * r ^ 3) (r ^ 3 / Complex.I) =
      ramanujanTheta (q ^ 2) (q ^ 4) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) := by
  have hr0 : r ≠ 0 := by
    intro hrz
    apply hq0
    rw [← hr, hrz]
    norm_num
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one q hq 3 (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one q hq 6 (by norm_num)
  have hr6 : r ^ 6 = q ^ 3 := by
    calc
      r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ = q ^ 3 := by rw [hr]
  have hrootProduct := ramanujanTheta_eq_thetaProduct
    (Complex.I * r ^ 3) (r ^ 3 / Complex.I)
    (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 3 hr0))
    (div_ne_zero (pow_ne_zero 3 hr0) Complex.I_ne_zero) (by
      have hab : (Complex.I * r ^ 3) * (r ^ 3 / Complex.I) = q ^ 3 := by
        field_simp
        exact hr6
      rw [hab]
      exact hq3)
  have htargetProduct := ramanujanTheta_eq_thetaProduct
    (q ^ 2) (q ^ 4) (pow_ne_zero 2 hq0) (pow_ne_zero 4 hq0) (by
      convert hq6 using 1 <;> (try rfl) <;> ring)
  have hpairRoot := qPochhammerInfinity_mul_neg
    (Complex.I * r ^ 3) (q ^ 3) hq3
  have hIroot : (Complex.I * r ^ 3) ^ 2 = -q ^ 3 := by
    calc
      (Complex.I * r ^ 3) ^ 2 = -(r ^ 6) := by
        rw [mul_pow, Complex.I_sq]
        ring
      _ = -q ^ 3 := by rw [hr6]
  have hq3sq : (q ^ 3) ^ 2 = q ^ 6 := by ring
  have hpairRoot' :
      qPochhammerInfinity (-(Complex.I * r ^ 3)) (q ^ 3) *
          qPochhammerInfinity (Complex.I * r ^ 3) (q ^ 3) =
        qPochhammerInfinity (-q ^ 3) (q ^ 6) := by
    calc
      qPochhammerInfinity (-(Complex.I * r ^ 3)) (q ^ 3) *
          qPochhammerInfinity (Complex.I * r ^ 3) (q ^ 3) =
        qPochhammerInfinity (Complex.I * r ^ 3) (q ^ 3) *
          qPochhammerInfinity (-(Complex.I * r ^ 3)) (q ^ 3) := by ring
      _ = qPochhammerInfinity ((Complex.I * r ^ 3) ^ 2) ((q ^ 3) ^ 2) :=
        hpairRoot
      _ = qPochhammerInfinity (-q ^ 3) (q ^ 6) := by
        rw [hIroot, hq3sq]
  have hsplit := qPochhammerInfinity_even_odd (q ^ 3) (q ^ 3) hq3
  have hsplit' :
      qPochhammerInfinity (q ^ 3) (q ^ 3) =
        qPochhammerInfinity (q ^ 3) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) := by
    convert hsplit using 1 <;> (try rfl) <;> ring
  have hpairQ3 := qPochhammerInfinity_mul_neg (q ^ 3) (q ^ 6) hq6
  have hpairQ3' :
      qPochhammerInfinity (-q ^ 3) (q ^ 6) *
          qPochhammerInfinity (q ^ 3) (q ^ 6) =
        qPochhammerInfinity (q ^ 6) (q ^ 12) := by
    rw [mul_comm]
    convert hpairQ3 using 1 <;> (try rfl) <;> ring
  have hresidue := residueProductBridge q hq
  rw [hrootProduct, htargetProduct]
  unfold ramanujanThetaProduct
  have hrootBase :
      (Complex.I * r ^ 3) * (r ^ 3 / Complex.I) = q ^ 3 := by
    field_simp
    exact hr6
  have hnegSecond : -(r ^ 3 / Complex.I) = Complex.I * r ^ 3 := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  rw [hrootBase]
  have htargetBase : q ^ 2 * q ^ 4 = q ^ 6 := by ring
  rw [htargetBase, hnegSecond, hpairRoot', hsplit']
  calc
    qPochhammerInfinity (-q ^ 3) (q ^ 6) *
          (qPochhammerInfinity (q ^ 3) (q ^ 6) *
            qPochhammerInfinity (q ^ 6) (q ^ 6)) =
        (qPochhammerInfinity (-q ^ 3) (q ^ 6) *
          qPochhammerInfinity (q ^ 3) (q ^ 6)) *
            qPochhammerInfinity (q ^ 6) (q ^ 6) := by ring
    _ = qPochhammerInfinity (q ^ 6) (q ^ 12) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) := by rw [hpairQ3']
    _ = (qPochhammerInfinity (-q ^ 2) (q ^ 6) *
          qPochhammerInfinity (-q ^ 4) (q ^ 6) *
            qPochhammerInfinity (q ^ 2) (q ^ 4)) *
              qPochhammerInfinity (q ^ 6) (q ^ 6) := by rw [hresidue]
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 6) *
          qPochhammerInfinity (-q ^ 4) (q ^ 6) *
            qPochhammerInfinity (q ^ 6) (q ^ 6) *
              qPochhammerInfinity (q ^ 2) (q ^ 4) := by ring

/-- Gauss's product and even--odd splitting identify the denominator left
by Entry 5.3.1 after replacing its nome by a square root. -/
theorem eulerPsiBridge (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity q q =
      Chapter01.Entry_1_6_6.psi (-q) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) := by
  have hnegq : ‖-q‖ < 1 := by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q) (by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using hnegq)
  have hsplitAlt := qPochhammerInfinity_even_odd q (-q) hnegq
  have hsplitAlt' :
      qPochhammerInfinity q (-q) =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert hsplitAlt using 1 <;> (try rfl) <;> ring
  have hsplitEuler := qPochhammerInfinity_even_odd q q hq
  have hsplitEuler' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    convert hsplitEuler using 1 <;> (try rfl) <;> ring
  have hrecip := Chapter01.Entry_1_5_3.reciprocalProduct (q ^ 2) (by
    simpa [Chapter01.Entry_1_5_3.chapterDomain] using hq2)
  have hrecip' :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) = 1 := by
    convert hrecip using 1 <;> (try rfl) <;> ring
  rw [hsplitEuler', hpsi]
  rw [show (-q) ^ 2 = q ^ 2 by ring, neg_neg, hsplitAlt']
  calc
    qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2) * 1 := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2) *
            (qPochhammerInfinity (-q ^ 2) (q ^ 2) *
              qPochhammerInfinity (q ^ 2) (q ^ 4)) := by rw [hrecip']
    _ = (qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2))) *
              qPochhammerInfinity (q ^ 2) (q ^ 4) := by ring

/-- The paired finite products in the imaginary specialization are exactly
the single numerator printed in Entry 5.3.2. -/
theorem sourceTerm_eq_specializedTerm
    (q r : ℂ) (hr : r ^ 2 = q) (n : ℕ) :
    sourceTerm q n = Entry_5_3_1.sourceTerm Complex.I r n := by
  have hnegDiv : -r / Complex.I = Complex.I * r := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  have hpair := Chapter02.Entry_2_3_1.finiteQPoch_mul_neg
    (-Complex.I * r) (r ^ 2) n
  have hparam : (-Complex.I * r) ^ 2 = -q := by
    rw [mul_pow, show (-Complex.I) ^ 2 = Complex.I ^ 2 by ring,
      Complex.I_sq, hr]
    ring
  have hbase : (r ^ 2) ^ 2 = q ^ 2 := by rw [hr]
  have hpair' :
      Upstream.finiteQPoch (-Complex.I * r) (r ^ 2) n *
          Upstream.finiteQPoch (Complex.I * r) (r ^ 2) n =
        Upstream.finiteQPoch (-q) (q ^ 2) n := by
    rw [hparam, hbase] at hpair
    simpa using hpair
  have hpow : r ^ (2 * n ^ 2) = q ^ (n ^ 2) := by
    calc
      r ^ (2 * n ^ 2) = (r ^ 2) ^ (n ^ 2) := by rw [pow_mul]
      _ = q ^ (n ^ 2) := by rw [hr]
  rw [sourceTerm, Entry_5_3_1.sourceTerm]
  rw [hnegDiv, hpair', hpow, hr]

theorem sourceSeries_eq_specializedSeries (q r : ℂ) (hr : r ^ 2 = q) :
    sourceSeries q = Entry_5_3_1.sourceSeries Complex.I r := by
  unfold sourceSeries Entry_5_3_1.sourceSeries
  exact tsum_congr (sourceTerm_eq_specializedTerm q r hr)

theorem sourceTerm_summable (q : ℂ) (hq : sourceDomain q) :
    Summable (sourceTerm q) := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hrnorm := Chapter01.Entry_1_7_6.sqrt_norm_lt_one q r (by
    first | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hq
          | (delta Chapter01.Entry_1_7_6.chapterDomain; simpa [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] using hq)
          | (delta sourceDomain; simpa [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] using hq)
          | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain]) | simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain])
          | simpa [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] using hq ) hr
  exact (Entry_5_3_1.sourceTerm_summable Complex.I r hrnorm).congr
    (fun n => (sourceTerm_eq_specializedTerm q r hr n).symm)

/-- The three exact bridges used in the source's square-root specialization
of Entry 5.3.1.  All dependence on the chosen root disappears. -/
theorem relationToSource
    (q r : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) (hr : r ^ 2 = q) :
    sourceSeries q = Entry_5_3_1.sourceSeries Complex.I r ∧
      ramanujanTheta (Complex.I * r ^ 3) (r ^ 3 / Complex.I) =
        ramanujanTheta (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) ∧
      qPochhammerInfinity q q =
        Chapter01.Entry_1_6_6.psi (-q) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) := by
  exact ⟨sourceSeries_eq_specializedSeries q r hr,
    thetaProductBridge q r hq hq0 hr, eulerPsiBridge q hq⟩

/-- The identity follows from Entry 5.3.1 away from zero. -/
theorem identity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    statement q := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hrnorm := Chapter01.Entry_1_7_6.sqrt_norm_lt_one q r (by
    first | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hq
          | (delta Chapter01.Entry_1_7_6.chapterDomain; simpa [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] using hq)
          | (delta sourceDomain; simpa [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] using hq)
          | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain]) | simp [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain])
          | simpa [Chapter01.Entry_1_7_6.chapterDomain, sourceDomain] using hq ) hr
  have hold := Entry_5_3_1.identity Complex.I r ⟨Complex.I_ne_zero, hrnorm⟩
  rcases relationToSource q r hq hq0 hr with ⟨hseries, htheta, heuler⟩
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hproduct : qPochhammerInfinity (q ^ 2) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 4) hq2 hq4
  rw [Entry_5_3_1.statement] at hold
  rw [statement, hseries, hold, htheta, hr, heuler]
  exact mul_div_mul_right _ _ hproduct

/-- At `q=0`, the printed series and quotient both equal one. -/
theorem identity_zero : statement 0 := by
  have hfinite : ∀ n : ℕ, RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [RNotesQseries.qPochhammer_succ, ih]
        simp
  have hsource : sourceSeries 0 = 1 := by
    rw [sourceSeries, tsum_eq_single 0]
    · simp [sourceTerm, hfinite]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [sourceTerm, hfinite]
  have htheta : ramanujanTheta ((0 : ℂ) ^ 2) (0 ^ 4) = 1 := by
    simpa using ramanujanTheta_right_zero (0 : ℂ)
  have hpsi : Chapter01.Entry_1_6_6.psi (-(0 : ℂ)) = 1 := by
    have h := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (0 : ℂ) (by
      norm_num [Chapter01.Entry_1_6_6.chapterDomain])
    simpa [qPochhammerInfinity, qPochhammerFactor] using h
  rw [statement, hsource, htheta, hpsi, div_one]

/-- Faithful formalization of Part II, Entry 5.3.2. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact identity_of_ne_zero q hq hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_2


