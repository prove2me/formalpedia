-- Prove2me | Definitions.hex_51.hex_70.Def_RNotes_PartII_Chapter03_Entry_3_6_6_SourceAlgebra
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6_SourceAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:47:16.518467+00:00
-- url     : https://prove2.me/theorems/5170a2b3-ca8e-5b00-8346-dd26ba9666aa
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6_SourceAlgebra
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6_SourceAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6_SourceAlgebra of the rnote repository at ff7e780a.

import Definitions.hex_62.hex_7c.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Sears

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Source algebra for Part I, Entry 12.3.4 at `a=i`

The specialization used in Part II, Entry 3.6.6 pairs two infinite products
whose base is `-q`.  Splitting their even and odd factors exposes the single
base-`q^2` product in equation (3.6.10).  This normalization also tracks the
factor `1+i` omitted twice in the printed proof of Part I, Entry 12.3.4.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6_SourceAlgebra

open RNotes

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

theorem squaredBaseDomain (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem shifted_negI_product (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-Complex.I) (-q) *
        qPochhammerInfinity (-Complex.I * q) (-q) =
      (1 + Complex.I) * qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
  have hminusQ : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  have hq2 := squaredBaseDomain q hq
  have hsplitFirst := qPochhammerInfinity_even_odd (-Complex.I) (-q) hminusQ
  have hsplitSecond :=
    qPochhammerInfinity_even_odd (-Complex.I * q) (-q) hminusQ
  have hone := qPochhammerInfinity_one_step (-Complex.I) (q ^ 2) hq2
  have hone' :
      qPochhammerInfinity (-Complex.I) (q ^ 2) =
        (1 + Complex.I) *
          qPochhammerInfinity (-Complex.I * q ^ 2) (q ^ 2) := by
    simpa using hone
  have hpairEven := qPochhammerInfinity_mul_neg
    (Complex.I * q ^ 2) (q ^ 2) hq2
  have hpairOdd := qPochhammerInfinity_mul_neg
    (Complex.I * q) (q ^ 2) hq2
  have hevenParameter : (Complex.I * q ^ 2) ^ 2 = -q ^ 4 := by
    rw [mul_pow, Complex.I_sq]
    ring
  have hoddParameter : (Complex.I * q) ^ 2 = -q ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hevenParameter] at hpairEven
  rw [hoddParameter] at hpairOdd
  have hbaseFourth : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [hbaseFourth] at hpairEven hpairOdd
  have hpairEven' :
      qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-Complex.I * q ^ 2) (q ^ 2) =
        qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
    simpa [neg_mul] using hpairEven
  have hpairOdd' :
      qPochhammerInfinity (Complex.I * q) (q ^ 2) *
          qPochhammerInfinity (-Complex.I * q) (q ^ 2) =
        qPochhammerInfinity (-q ^ 2) (q ^ 4) := by
    simpa [neg_mul] using hpairOdd
  have hsplitTarget :=
    qPochhammerInfinity_even_odd (-q ^ 2) (q ^ 2) hq2
  have hsplitTarget' :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
    rw [hbaseFourth] at hsplitTarget
    have hparameter : -q ^ 2 * q ^ 2 = -q ^ 4 := by ring
    rw [hparameter] at hsplitTarget
    exact hsplitTarget
  rw [hsplitFirst, hsplitSecond]
  rw [show (-q) ^ 2 = q ^ 2 by ring]
  rw [hone']
  rw [show (-Complex.I) * (-q) = Complex.I * q by ring]
  rw [show (-Complex.I * q) * (-q) = Complex.I * q ^ 2 by ring]
  calc
    ((1 + Complex.I) *
          qPochhammerInfinity (-Complex.I * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (Complex.I * q) (q ^ 2)) *
        (qPochhammerInfinity (-Complex.I * q) (q ^ 2) *
          qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2)) =
      (1 + Complex.I) *
        (qPochhammerInfinity (Complex.I * q) (q ^ 2) *
          qPochhammerInfinity (-Complex.I * q) (q ^ 2)) *
        (qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-Complex.I * q ^ 2) (q ^ 2)) := by ring
    _ = (1 + Complex.I) *
        qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
      rw [hpairOdd', hpairEven']
    _ = (1 + Complex.I) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
      rw [hsplitTarget']
      ring

theorem one_add_I_ne_zero : (1 : ℂ) + Complex.I ≠ 0 := by
  intro hzero
  have hreal := congrArg Complex.re hzero
  norm_num at hreal

end RNotes.PartII.Chapter03.Entry_3_6_6_SourceAlgebra


