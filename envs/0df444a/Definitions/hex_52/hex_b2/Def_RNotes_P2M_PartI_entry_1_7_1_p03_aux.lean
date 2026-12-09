-- Prove2me | Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
-- name    : RNotes_P2M_PartI_entry_1_7_1_p03_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T06:32:52.87337+00:00
-- url     : https://prove2.me/theorems/52b2c7aa-bd0a-5958-a438-ceb326263d4f
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_p03_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_p03_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_p03_aux of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_a8.hex_68.Def_RNotes_P2M_PartI_entry_1_7_1_p05_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.7.1 (iii)

Route: `.goedel/route-1_7_1_p345.md`.
Lemmas 23-24; the node file `entry_1_7_1_p03.lean` proves Lemma 25.
-/
namespace RamanujanLostNotebook.PartI

/-- Lemma 23: exact product form of `ch1R` in rnote's product notation. -/
theorem p71_ch1R_prod (t : ℂ) (ht : t.re < 0) :
    ch1R t = Complex.exp (t / 5) *
      (RNotes.qPochhammerInfinity (Complex.exp t) ((Complex.exp t) ^ 5) *
        RNotes.qPochhammerInfinity ((Complex.exp t) ^ 4) ((Complex.exp t) ^ 5)) /
      (RNotes.qPochhammerInfinity ((Complex.exp t) ^ 2) ((Complex.exp t) ^ 5) *
        RNotes.qPochhammerInfinity ((Complex.exp t) ^ 3) ((Complex.exp t) ^ 5)) := by
  have h2 : Complex.exp (2 * t) = (Complex.exp t) ^ 2 := p71_exp_nat t 2
  have h3 : Complex.exp (3 * t) = (Complex.exp t) ^ 3 := p71_exp_nat t 3
  have h4 : Complex.exp (4 * t) = (Complex.exp t) ^ 4 := p71_exp_nat t 4
  have h5 : Complex.exp (5 * t) = (Complex.exp t) ^ 5 := p71_exp_nat t 5
  unfold ch1R
  rw [h2, h3, h4, h5]
  rw [p71_qPochInf_eq, p71_qPochInf_eq, p71_qPochInf_eq, p71_qPochInf_eq]

/-- Lemma 20, quotient form. -/
theorem p71_product_plus_quot (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (q ^ 2) (q ^ 8) *
      (RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5)) /
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5))
    = RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) /
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10)) := by
  have h20 := p71_product_plus q hq0 hq
  have hD5 : RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
      RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5) ≠ 0 :=
    mul_ne_zero (p71_qPoch_ne q hq0 hq 1 5 (by norm_num) (by norm_num))
      (p71_qPoch_ne q hq0 hq 4 5 (by norm_num) (by norm_num))
  have hQ : (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10)) ≠ 0 := by
    apply mul_ne_zero
    apply mul_ne_zero
    apply mul_ne_zero
    · exact p71_qPoch_ne q hq0 hq 1 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_neg_ne q hq0 hq 3 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_neg_ne q hq0 hq 7 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_ne q hq0 hq 9 10 (by norm_num) (by norm_num)
  rw [div_eq_div_iff hD5 hQ]
  exact h20

end RamanujanLostNotebook.PartI


