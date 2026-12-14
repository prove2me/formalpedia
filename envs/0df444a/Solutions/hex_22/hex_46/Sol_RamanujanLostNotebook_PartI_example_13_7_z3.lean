-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.example_13_7_z3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:33.105875+00:00
-- url     : https://prove2.me/submissions/25a74a21-991f-4108-962b-54fa709c37d7

import Definitions.hex_00.hex_fd.Def_RNotes_P2M_PartI_example_13_7_z2_aux
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.example_13_7_z3`

Title: Normalized small-zero expansion 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 3.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

noncomputable section

private def P137 : Polynomial ℝ := 1 - Polynomial.X^3 + Polynomial.X^4 - 2*Polynomial.X^5 + 4*Polynomial.X^6 - 7*Polynomial.X^7 + 11*Polynomial.X^8 - 17*Polynomial.X^9 + 27*Polynomial.X^10 - 43*Polynomial.X^11 + 68*Polynomial.X^12 - 112*Polynomial.X^13 + 196*Polynomial.X^14

private def L137_0 : Polynomial ℝ := (1 - Polynomial.X) * (1 - Polynomial.X^2) * (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6)
private def L137_1 : Polynomial ℝ := (1 - Polynomial.X^2) * (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6)
private def L137_2 : Polynomial ℝ := (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6)
private def L137_3 : Polynomial ℝ := (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6)
private def L137_4 : Polynomial ℝ := (1 - Polynomial.X^5) * (1 - Polynomial.X^6)
private def L137_5 : Polynomial ℝ := (1 - Polynomial.X^6)
private def L137_6 : Polynomial ℝ := 1

private def r137_6 : Polynomial ℝ := Polynomial.X^12
private def r137_5 : Polynomial ℝ := -2*Polynomial.X^12 + Polynomial.X^6
private def r137_4 : Polynomial ℝ := -11*Polynomial.X^14 + 8*Polynomial.X^13 - 2*Polynomial.X^12 + 2*Polynomial.X^11 - Polynomial.X^10 + Polynomial.X^9 - Polynomial.X^8 - Polynomial.X^7 - Polynomial.X^6 + Polynomial.X^2
private def r137_3 : Polynomial ℝ := -44*Polynomial.X^14 + 28*Polynomial.X^13 - 21*Polynomial.X^12 + 14*Polynomial.X^11 - 9*Polynomial.X^10 + 6*Polynomial.X^9 - 3*Polynomial.X^8 + 3*Polynomial.X^7 - Polynomial.X^6 - Polynomial.X^4 - Polynomial.X^2 + 1
private def r137_2 : Polynomial ℝ := 21*Polynomial.X^14 - 17*Polynomial.X^13 + 9*Polynomial.X^12 - 2*Polynomial.X^11 + 2*Polynomial.X^10 + 3*Polynomial.X^9 - 2*Polynomial.X^8 + 2*Polynomial.X^7 - 3*Polynomial.X^6 - Polynomial.X^4 + Polynomial.X^2
private def r137_1 : Polynomial ℝ := -7*Polynomial.X^14 + 8*Polynomial.X^13 - 4*Polynomial.X^12 + 3*Polynomial.X^11 - 2*Polynomial.X^10 + Polynomial.X^9 - Polynomial.X^8 - Polynomial.X^7 + Polynomial.X^6
private def r137_0 : Polynomial ℝ := 0

private def R137_6 : Polynomial ℝ := Polynomial.X^12 * L137_6
private def R137_5 : Polynomial ℝ := Polynomial.X^6 * L137_5 - P137 * R137_6
private def R137_4 : Polynomial ℝ := Polynomial.X^2 * L137_4 - P137 * R137_5
private def R137_3 : Polynomial ℝ := L137_3 - P137 * R137_4
private def R137_2 : Polynomial ℝ := L137_2 - P137 * R137_3
private def R137_1 : Polynomial ℝ := Polynomial.X^2 * L137_1 - P137 * R137_2
private def R137_0 : Polynomial ℝ := Polynomial.X^6 * L137_0 - P137 * R137_1

private def w137_5 : Polynomial ℝ := -196*Polynomial.X^11 + 112*Polynomial.X^10 - 68*Polynomial.X^9 + 43*Polynomial.X^8 - 27*Polynomial.X^7 + 17*Polynomial.X^6 - 11*Polynomial.X^5 + 7*Polynomial.X^4 - 4*Polynomial.X^3 + 2*Polynomial.X^2 - Polynomial.X + 1
private def w137_4 : Polynomial ℝ := 392*Polynomial.X^11 - 224*Polynomial.X^10 + 136*Polynomial.X^9 - 86*Polynomial.X^8 + 54*Polynomial.X^7 - 34*Polynomial.X^6 - 174*Polynomial.X^5 + 98*Polynomial.X^4 - 60*Polynomial.X^3 + 39*Polynomial.X^2 - 25*Polynomial.X + 15
private def w137_3 : Polynomial ℝ := 2156*Polynomial.X^13 - 2800*Polynomial.X^12 + 2036*Polynomial.X^11 - 1633*Polynomial.X^10 + 1197*Polynomial.X^9 - 933*Polynomial.X^8 + 773*Polynomial.X^7 - 280*Polynomial.X^6 + 378*Polynomial.X^5 - 221*Polynomial.X^4 + 129*Polynomial.X^3 - 82*Polynomial.X^2 - 150*Polynomial.X + 88
private def w137_2 : Polynomial ℝ := 8624*Polynomial.X^13 - 10416*Polynomial.X^12 + 10244*Polynomial.X^11 - 8892*Polynomial.X^10 + 7152*Polynomial.X^9 - 5543*Polynomial.X^8 + 4001*Polynomial.X^7 - 3070*Polynomial.X^6 + 2078*Polynomial.X^5 - 1261*Polynomial.X^4 + 958*Polynomial.X^3 - 586*Polynomial.X^2 + 530*Polynomial.X - 304
private def w137_1 : Polynomial ℝ := -4116*Polynomial.X^13 + 5684*Polynomial.X^12 - 5096*Polynomial.X^11 + 3459*Polynomial.X^10 - 2526*Polynomial.X^9 + 975*Polynomial.X^8 - 258*Polynomial.X^7 - 193*Polynomial.X^6 + 688*Polynomial.X^5 - 409*Polynomial.X^4 + 465*Polynomial.X^3 - 284*Polynomial.X^2 - 8*Polynomial.X - 17
private def w137_0 : Polynomial ℝ := 1372*Polynomial.X^13 - 2351*Polynomial.X^12 + 2155*Polynomial.X^11 - 1882*Polynomial.X^10 + 1533*Polynomial.X^9 - 1131*Polynomial.X^8 + 895*Polynomial.X^7 - 356*Polynomial.X^6 + 38*Polynomial.X^5 - 31*Polynomial.X^4 + 14*Polynomial.X^3 - 8*Polynomial.X^2 - Polynomial.X + 5

private lemma h137_6 : Polynomial.X^15 ∣ R137_6 - r137_6 := by
  simp only [R137_6, r137_6, L137_6, mul_one, sub_self]
  exact dvd_zero _

private lemma h137_5 : Polynomial.X^15 ∣ R137_5 - r137_5 := by
  have hw : Polynomial.X^15 ∣ (Polynomial.X^6 * L137_5 - P137 * r137_6 - r137_5) := by
    refine ⟨w137_5, ?_⟩
    simp only [w137_5, r137_6, r137_5, L137_5, P137]
    ring
  have hdecomp : R137_5 - r137_5 = -P137 * (R137_6 - r137_6) + (Polynomial.X^6 * L137_5 - P137 * r137_6 - r137_5) := by
    simp only [R137_5]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_6 _) hw

private lemma h137_4 : Polynomial.X^15 ∣ R137_4 - r137_4 := by
  have hw : Polynomial.X^15 ∣ (Polynomial.X^2 * L137_4 - P137 * r137_5 - r137_4) := by
    refine ⟨w137_4, ?_⟩
    simp only [w137_4, r137_5, r137_4, L137_4, P137]
    ring
  have hdecomp : R137_4 - r137_4 = -P137 * (R137_5 - r137_5) + (Polynomial.X^2 * L137_4 - P137 * r137_5 - r137_4) := by
    simp only [R137_4]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_5 _) hw

private lemma h137_3 : Polynomial.X^15 ∣ R137_3 - r137_3 := by
  have hw : Polynomial.X^15 ∣ (L137_3 - P137 * r137_4 - r137_3) := by
    refine ⟨w137_3, ?_⟩
    simp only [w137_3, r137_4, r137_3, L137_3, P137]
    ring
  have hdecomp : R137_3 - r137_3 = -P137 * (R137_4 - r137_4) + (L137_3 - P137 * r137_4 - r137_3) := by
    simp only [R137_3]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4 _) hw

private lemma h137_2 : Polynomial.X^15 ∣ R137_2 - r137_2 := by
  have hw : Polynomial.X^15 ∣ (L137_2 - P137 * r137_3 - r137_2) := by
    refine ⟨w137_2, ?_⟩
    simp only [w137_2, r137_3, r137_2, L137_2, P137]
    ring
  have hdecomp : R137_2 - r137_2 = -P137 * (R137_3 - r137_3) + (L137_2 - P137 * r137_3 - r137_2) := by
    simp only [R137_2]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_3 _) hw

private lemma h137_1 : Polynomial.X^15 ∣ R137_1 - r137_1 := by
  have hw : Polynomial.X^15 ∣ (Polynomial.X^2 * L137_1 - P137 * r137_2 - r137_1) := by
    refine ⟨w137_1, ?_⟩
    simp only [w137_1, r137_2, r137_1, L137_1, P137]
    ring
  have hdecomp : R137_1 - r137_1 = -P137 * (R137_2 - r137_2) + (Polynomial.X^2 * L137_1 - P137 * r137_2 - r137_1) := by
    simp only [R137_1]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_2 _) hw

private lemma h137_0 : Polynomial.X^15 ∣ R137_0 - r137_0 := by
  have hw : Polynomial.X^15 ∣ (Polynomial.X^6 * L137_0 - P137 * r137_1 - r137_0) := by
    refine ⟨w137_0, ?_⟩
    simp only [w137_0, r137_1, r137_0, L137_0, P137]
    ring
  have hdecomp : R137_0 - r137_0 = -P137 * (R137_1 - r137_1) + (Polynomial.X^6 * L137_0 - P137 * r137_1 - r137_0) := by
    simp only [R137_0]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_1 _) hw

private lemma h137_eval : ∀ q : ℝ, H137 q 3 7 (P137.eval q) = R137_0.eval q := by
  intro q
  have e0 : e137 3 0 = 6 := by decide
  have e1 : e137 3 1 = 2 := by decide
  have e2 : e137 3 2 = 0 := by decide
  have e3 : e137 3 3 = 0 := by decide
  have e4 : e137 3 4 = 2 := by decide
  have e5 : e137 3 5 = 6 := by decide
  have e6 : e137 3 6 = 12 := by decide
  simp only [H137, Finset.sum_range_succ, Finset.sum_range_zero,
    e0, e1, e2, e3, e4, e5, e6, P137, R137_0, R137_1, R137_2, R137_3, R137_4, R137_5, R137_6,
    L137_0, L137_1, L137_2, L137_3, L137_4, L137_5, L137_6]
  norm_num [Finset.prod_range_succ, Finset.prod_Icc_succ_top]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 6 * ch13KInfRoot q 3 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 3 + (1 : ℝ) * q ^ 4 + (-2 : ℝ) * q ^ 5 + (4 : ℝ) * q ^ 6 + (-7 : ℝ) * q ^ 7 + (11 : ℝ) * q ^ 8 + (-17 : ℝ) * q ^ 9 + (27 : ℝ) * q ^ 10 + (-43 : ℝ) * q ^ 11 + (68 : ℝ) * q ^ 12 + (-112 : ℝ) * q ^ 13 + (196 : ℝ) * q ^ 14))
      (fun q : ℝ => q ^ 15) := by
  have hP0 : P137.eval 0 = 1 := by simp [P137]
  have hdiv : ∃ W : Polynomial ℝ, ∀ q, H137 q 3 7 (P137.eval q) = q^15 * W.eval q := by
    have h0' : Polynomial.X^15 ∣ R137_0 := by
      simpa [r137_0] using h137_0
    obtain ⟨W, hW⟩ := h0'
    refine ⟨W, ?_⟩
    intro q
    rw [h137_eval q, hW, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hmain : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => x137 q 3 - P137.eval q)
      (fun q : ℝ => q ^ 15) := by
    exact normalized_root_expansion 3 15 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) P137 hP0 hdiv
  have hfun : (fun q : ℝ => x137 q 3 - P137.eval q) =
      (fun q : ℝ => -q ^ 6 * ch13KInfRoot q 3 -
        ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 3 + (1 : ℝ) * q ^ 4 + (-2 : ℝ) * q ^ 5 + (4 : ℝ) * q ^ 6 + (-7 : ℝ) * q ^ 7 + (11 : ℝ) * q ^ 8 + (-17 : ℝ) * q ^ 9 + (27 : ℝ) * q ^ 10 + (-43 : ℝ) * q ^ 11 + (68 : ℝ) * q ^ 12 + (-112 : ℝ) * q ^ 13 + (196 : ℝ) * q ^ 14)) := by
    funext q
    simp only [x137, P137, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  rw [← hfun]
  exact hmain
