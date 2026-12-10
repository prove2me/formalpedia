-- Prove2me | Definitions.hex_44.hex_21.Def_RNotes_P2M_PartI_entry_1_7_1_p03
-- name    : RNotes_P2M_PartI_entry_1_7_1_p03
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:17:21.850008+00:00
-- url     : https://prove2.me/theorems/442192eb-5b67-540d-a4cf-8ca48490fde8
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_p03
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_p03` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_p03 of the rnote repository at 2f29395f.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_1_p03`

Title: Theta refinement 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.1, p. 28, eq. (iii).
Follows from: entry_1_7_1_p05 (equation (v)) and the product form of `ch1R`.
-/
namespace RamanujanLostNotebook.PartI
theorem entry_1_7_1_p03 (t : ℂ) (ht : t.re < 0) :
    ((thetaPsi (((Complex.exp (t)) ^ 2))) + ((Complex.exp (t)) * (thetaPsi (((Complex.exp (t)) ^ 10))))) = (((Complex.exp ((t / 5))) * (ramanujanTheta (((Complex.exp (t)) ^ 2)) (((Complex.exp (t)) ^ 8)))) / (ch1R (t))) := by
  obtain ⟨hq0, hq, hpow⟩ := p71_disk_data t ht
  rw [p71_ramanujanTheta_eq]
  have hcross := p71_cross_v (Complex.exp t) hq
  have h20q := p71_product_plus_quot (Complex.exp t) hq0 hq
  simp only [pow_one] at hcross h20q
  have hR := p71_ch1R_prod t ht
  have hr : Complex.exp (t / 5) ≠ 0 := Complex.exp_ne_zero _
  have hD5 : RNotes.qPochhammerInfinity (Complex.exp t) ((Complex.exp t) ^ 5) *
      RNotes.qPochhammerInfinity ((Complex.exp t) ^ 4) ((Complex.exp t) ^ 5) ≠ 0 :=
    mul_ne_zero (by simpa [pow_one] using p71_qPoch_ne _ hq0 hq 1 5 (by norm_num) (by norm_num))
      (p71_qPoch_ne _ hq0 hq 4 5 (by norm_num) (by norm_num))
  have hC5 : RNotes.qPochhammerInfinity ((Complex.exp t) ^ 2) ((Complex.exp t) ^ 5) *
      RNotes.qPochhammerInfinity ((Complex.exp t) ^ 3) ((Complex.exp t) ^ 5) ≠ 0 :=
    mul_ne_zero (p71_qPoch_ne _ hq0 hq 2 5 (by norm_num) (by norm_num))
      (p71_qPoch_ne _ hq0 hq 3 5 (by norm_num) (by norm_num))
  have hQ : (RNotes.qPochhammerInfinity (Complex.exp t) ((Complex.exp t) ^ 10) *
        RNotes.qPochhammerInfinity (-((Complex.exp t) ^ 3)) ((Complex.exp t) ^ 10) *
        RNotes.qPochhammerInfinity (-((Complex.exp t) ^ 7)) ((Complex.exp t) ^ 10) *
        RNotes.qPochhammerInfinity ((Complex.exp t) ^ 9) ((Complex.exp t) ^ 10)) ≠ 0 := by
    apply mul_ne_zero
    apply mul_ne_zero
    apply mul_ne_zero
    · simpa [pow_one] using p71_qPoch_ne _ hq0 hq 1 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_neg_ne _ hq0 hq 3 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_neg_ne _ hq0 hq 7 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_ne _ hq0 hq 9 10 (by norm_num) (by norm_num)
  have htheta : thetaPsi ((Complex.exp t) ^ 2) + Complex.exp t * thetaPsi ((Complex.exp t) ^ 10) =
      RNotes.qPochhammerInfinity ((Complex.exp t) ^ 10) ((Complex.exp t) ^ 10) /
        (RNotes.qPochhammerInfinity (Complex.exp t) ((Complex.exp t) ^ 10) *
          RNotes.qPochhammerInfinity (-((Complex.exp t) ^ 3)) ((Complex.exp t) ^ 10) *
          RNotes.qPochhammerInfinity (-((Complex.exp t) ^ 7)) ((Complex.exp t) ^ 10) *
          RNotes.qPochhammerInfinity ((Complex.exp t) ^ 9) ((Complex.exp t) ^ 10)) := by
    rw [eq_div_iff hQ]
    exact hcross
  rw [htheta, hR]
  have hrhs : Complex.exp (t / 5) *
      RNotes.ramanujanTheta ((Complex.exp t) ^ 2) ((Complex.exp t) ^ 8) /
      ((Complex.exp (t / 5) *
        (RNotes.qPochhammerInfinity (Complex.exp t) ((Complex.exp t) ^ 5) *
          RNotes.qPochhammerInfinity ((Complex.exp t) ^ 4) ((Complex.exp t) ^ 5))) /
         (RNotes.qPochhammerInfinity ((Complex.exp t) ^ 2) ((Complex.exp t) ^ 5) *
          RNotes.qPochhammerInfinity ((Complex.exp t) ^ 3) ((Complex.exp t) ^ 5)))
      = RNotes.ramanujanTheta ((Complex.exp t) ^ 2) ((Complex.exp t) ^ 8) *
        (RNotes.qPochhammerInfinity ((Complex.exp t) ^ 2) ((Complex.exp t) ^ 5) *
          RNotes.qPochhammerInfinity ((Complex.exp t) ^ 3) ((Complex.exp t) ^ 5)) /
        (RNotes.qPochhammerInfinity (Complex.exp t) ((Complex.exp t) ^ 5) *
          RNotes.qPochhammerInfinity ((Complex.exp t) ^ 4) ((Complex.exp t) ^ 5)) := by
    field_simp [hr, hD5, hC5]
  rw [hrhs]
  rw [← h20q]

end RamanujanLostNotebook.PartI


