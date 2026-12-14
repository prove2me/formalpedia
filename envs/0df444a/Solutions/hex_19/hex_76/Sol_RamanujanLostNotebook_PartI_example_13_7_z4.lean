-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.example_13_7_z4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:36.062095+00:00
-- url     : https://prove2.me/submissions/ad6c047d-5c04-4fd4-bd6a-7b814c8c1630

import Definitions.hex_00.hex_fd.Def_RNotes_P2M_PartI_example_13_7_z2_aux
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.example_13_7_z4`

Title: Normalized small-zero expansion 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 4.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

noncomputable section

private def P137_4 : Polynomial ℝ := 1 -Polynomial.X^4 + Polynomial.X^5 -2*Polynomial.X^6 + 4*Polynomial.X^7 -7*Polynomial.X^8 + 11*Polynomial.X^9 -17*Polynomial.X^10 + 27*Polynomial.X^11 -42*Polynomial.X^12 + 62*Polynomial.X^13 -91*Polynomial.X^14 + 138*Polynomial.X^15 -213*Polynomial.X^16 + 334*Polynomial.X^17 -549*Polynomial.X^18 + 957*Polynomial.X^19
private def L137_4_0 : Polynomial ℝ := (1 - Polynomial.X) * (1 - Polynomial.X^2) * (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7)
private def L137_4_1 : Polynomial ℝ := (1 - Polynomial.X^2) * (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7)
private def L137_4_2 : Polynomial ℝ := (1 - Polynomial.X^3) * (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7)
private def L137_4_3 : Polynomial ℝ := (1 - Polynomial.X^4) * (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7)
private def L137_4_4 : Polynomial ℝ := (1 - Polynomial.X^5) * (1 - Polynomial.X^6) * (1 - Polynomial.X^7)
private def L137_4_5 : Polynomial ℝ := (1 - Polynomial.X^6) * (1 - Polynomial.X^7)
private def L137_4_6 : Polynomial ℝ := (1 - Polynomial.X^7)
private def L137_4_7 : Polynomial ℝ := 1
private def r137_4_0 : Polynomial ℝ := 0
private def r137_4_1 : Polynomial ℝ := Polynomial.X^12 -Polynomial.X^13 -Polynomial.X^14 + Polynomial.X^16 -Polynomial.X^17 + 2*Polynomial.X^18 -4*Polynomial.X^19
private def r137_4_2 : Polynomial ℝ := Polynomial.X^6 -Polynomial.X^8 -Polynomial.X^9 -Polynomial.X^11 -2*Polynomial.X^13 + 9*Polynomial.X^14 -8*Polynomial.X^15 + 15*Polynomial.X^16 -26*Polynomial.X^17 + 47*Polynomial.X^18 -78*Polynomial.X^19
private def r137_4_3 : Polynomial ℝ := Polynomial.X^2 -Polynomial.X^5 -Polynomial.X^6 -2*Polynomial.X^7 + 2*Polynomial.X^8 -4*Polynomial.X^9 + 8*Polynomial.X^10 -11*Polynomial.X^11 + 25*Polynomial.X^12 -36*Polynomial.X^13 + 61*Polynomial.X^14 -109*Polynomial.X^15 + 188*Polynomial.X^16 -328*Polynomial.X^17 + 563*Polynomial.X^18 -999*Polynomial.X^19
private def r137_4_4 : Polynomial ℝ := 1 -Polynomial.X^2 -Polynomial.X^5 + Polynomial.X^6 -2*Polynomial.X^7 + 3*Polynomial.X^8 -3*Polynomial.X^9 + 5*Polynomial.X^10 -8*Polynomial.X^11 + 12*Polynomial.X^12 -19*Polynomial.X^13 + 28*Polynomial.X^14 -41*Polynomial.X^15 + 62*Polynomial.X^16 -93*Polynomial.X^17 + 152*Polynomial.X^18 -259*Polynomial.X^19
private def r137_4_5 : Polynomial ℝ := Polynomial.X^2 -Polynomial.X^6 -Polynomial.X^8 -Polynomial.X^9 + Polynomial.X^10 -Polynomial.X^11 + 3*Polynomial.X^12 -3*Polynomial.X^13 + 7*Polynomial.X^14 -10*Polynomial.X^15 + 15*Polynomial.X^16 -26*Polynomial.X^17 + 39*Polynomial.X^18 -56*Polynomial.X^19
private def r137_4_6 : Polynomial ℝ := Polynomial.X^6 -Polynomial.X^12 -Polynomial.X^13 + Polynomial.X^16 -Polynomial.X^17 + 2*Polynomial.X^18 -4*Polynomial.X^19
private def r137_4_7 : Polynomial ℝ := Polynomial.X^12
private def R137_4_7 : Polynomial ℝ := Polynomial.X^12 * L137_4_7
private def R137_4_6 : Polynomial ℝ := Polynomial.X^6 * L137_4_6 - P137_4 * R137_4_7
private def R137_4_5 : Polynomial ℝ := Polynomial.X^2 * L137_4_5 - P137_4 * R137_4_6
private def R137_4_4 : Polynomial ℝ := Polynomial.X^0 * L137_4_4 - P137_4 * R137_4_5
private def R137_4_3 : Polynomial ℝ := Polynomial.X^0 * L137_4_3 - P137_4 * R137_4_4
private def R137_4_2 : Polynomial ℝ := Polynomial.X^2 * L137_4_2 - P137_4 * R137_4_3
private def R137_4_1 : Polynomial ℝ := Polynomial.X^6 * L137_4_1 - P137_4 * R137_4_2
private def R137_4_0 : Polynomial ℝ := Polynomial.X^12 * L137_4_0 - P137_4 * R137_4_1
private def w137_4_0 : Polynomial ℝ := 11 -16*Polynomial.X + 25*Polynomial.X^2 -46*Polynomial.X^3 + 69*Polynomial.X^4 -111*Polynomial.X^5 + 169*Polynomial.X^6 -261*Polynomial.X^7 + 409*Polynomial.X^8 -634*Polynomial.X^9 + 1016*Polynomial.X^10 -1693*Polynomial.X^11 + 1188*Polynomial.X^12 -231*Polynomial.X^13 + 1861*Polynomial.X^14 -3027*Polynomial.X^15 + 3391*Polynomial.X^16 -4110*Polynomial.X^17 + 3829*Polynomial.X^18 + Polynomial.X^19 -Polynomial.X^20
private def w137_4_1 : Polynomial ℝ := 134 -244*Polynomial.X + 431*Polynomial.X^2 -754*Polynomial.X^3 + 1214*Polynomial.X^4 -2079*Polynomial.X^5 + 1824*Polynomial.X^6 -2791*Polynomial.X^7 + 5871*Polynomial.X^8 -7563*Polynomial.X^9 + 11702*Polynomial.X^10 -16435*Polynomial.X^11 + 25423*Polynomial.X^12 -37136*Polynomial.X^13 + 45350*Polynomial.X^14 -60941*Polynomial.X^15 + 76737*Polynomial.X^16 -87801*Polynomial.X^17 + 74646*Polynomial.X^18
private def w137_4_2 : Polynomial ℝ := 1907 -3413*Polynomial.X + 4412*Polynomial.X^2 -7929*Polynomial.X^3 + 12476*Polynomial.X^4 -18942*Polynomial.X^5 + 32323*Polynomial.X^6 -48050*Polynomial.X^7 + 71808*Polynomial.X^8 -105666*Polynomial.X^9 + 152374*Polynomial.X^10 -219936*Polynomial.X^11 + 302826*Polynomial.X^12 -419477*Polynomial.X^13 + 574858*Polynomial.X^14 -760817*Polynomial.X^15 + 956649*Polynomial.X^16 -1087242*Polynomial.X^17 + 956043*Polynomial.X^18
private def w137_4_3 : Polynomial ℝ := 503 -773*Polynomial.X + 2851*Polynomial.X^2 -4729*Polynomial.X^3 + 7491*Polynomial.X^4 -10568*Polynomial.X^5 + 15462*Polynomial.X^6 -21475*Polynomial.X^7 + 29104*Polynomial.X^8 -41084*Polynomial.X^9 + 56997*Polynomial.X^10 -77321*Polynomial.X^11 + 103179*Polynomial.X^12 -134367*Polynomial.X^13 + 172455*Polynomial.X^14 -216326*Polynomial.X^15 + 258955*Polynomial.X^16 -287655*Polynomial.X^17 + 247863*Polynomial.X^18
private def w137_4_4 : Polynomial ℝ := 543 -986*Polynomial.X + 95*Polynomial.X^2 -209*Polynomial.X^3 + 308*Polynomial.X^4 -437*Polynomial.X^5 + 2197*Polynomial.X^6 -3348*Polynomial.X^7 + 6761*Polynomial.X^8 -9050*Polynomial.X^9 + 12604*Polynomial.X^10 -18192*Polynomial.X^11 + 23858*Polynomial.X^12 -33215*Polynomial.X^13 + 42524*Polynomial.X^14 -53583*Polynomial.X^15 + 64997*Polynomial.X^16 -68067*Polynomial.X^17 + 53592*Polynomial.X^18
private def w137_4_5 : Polynomial ℝ := 89 -136*Polynomial.X + 212*Polynomial.X^2 -336*Polynomial.X^3 + 553*Polynomial.X^4 -971*Polynomial.X^5 + 29*Polynomial.X^6 -47*Polynomial.X^7 + 72*Polynomial.X^8 -105*Polynomial.X^9 + 130*Polynomial.X^10 -113*Polynomial.X^11 + 1738*Polynomial.X^12 -1187*Polynomial.X^13 + 1861*Polynomial.X^14 -3026*Polynomial.X^15 + 3391*Polynomial.X^16 -4110*Polynomial.X^17 + 3828*Polynomial.X^18
private def w137_4_6 : Polynomial ℝ := 7 -11*Polynomial.X + 17*Polynomial.X^2 -27*Polynomial.X^3 + 42*Polynomial.X^4 -62*Polynomial.X^5 + 91*Polynomial.X^6 -138*Polynomial.X^7 + 213*Polynomial.X^8 -334*Polynomial.X^9 + 549*Polynomial.X^10 -957*Polynomial.X^11
private def w137_4_7 : Polynomial ℝ := 0

private lemma h137_4_7 : Polynomial.X^20 ∣ R137_4_7 - r137_4_7 := by
  simp only [R137_4_7, r137_4_7, L137_4_7, mul_one, sub_self]
  exact dvd_zero _
private lemma h137_4_6 : Polynomial.X^20 ∣ R137_4_6 - r137_4_6 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^6 * L137_4_6 - P137_4 * r137_4_7 - r137_4_6) := by
    refine ⟨w137_4_6, ?_⟩
    simp only [w137_4_6, r137_4_7, r137_4_6, L137_4_6, P137_4]
    ring
  have hdecomp : R137_4_6 - r137_4_6 = -P137_4 * (R137_4_7 - r137_4_7) + (Polynomial.X^6 * L137_4_6 - P137_4 * r137_4_7 - r137_4_6) := by
    simp only [R137_4_6]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_7 _) hw
private lemma h137_4_5 : Polynomial.X^20 ∣ R137_4_5 - r137_4_5 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^2 * L137_4_5 - P137_4 * r137_4_6 - r137_4_5) := by
    refine ⟨w137_4_5, ?_⟩
    simp only [w137_4_5, r137_4_6, r137_4_5, L137_4_5, P137_4]
    ring
  have hdecomp : R137_4_5 - r137_4_5 = -P137_4 * (R137_4_6 - r137_4_6) + (Polynomial.X^2 * L137_4_5 - P137_4 * r137_4_6 - r137_4_5) := by
    simp only [R137_4_5]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_6 _) hw
private lemma h137_4_4 : Polynomial.X^20 ∣ R137_4_4 - r137_4_4 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^0 * L137_4_4 - P137_4 * r137_4_5 - r137_4_4) := by
    refine ⟨w137_4_4, ?_⟩
    simp only [w137_4_4, r137_4_5, r137_4_4, L137_4_4, P137_4]
    ring
  have hdecomp : R137_4_4 - r137_4_4 = -P137_4 * (R137_4_5 - r137_4_5) + (Polynomial.X^0 * L137_4_4 - P137_4 * r137_4_5 - r137_4_4) := by
    simp only [R137_4_4]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_5 _) hw
private lemma h137_4_3 : Polynomial.X^20 ∣ R137_4_3 - r137_4_3 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^0 * L137_4_3 - P137_4 * r137_4_4 - r137_4_3) := by
    refine ⟨w137_4_3, ?_⟩
    simp only [w137_4_3, r137_4_4, r137_4_3, L137_4_3, P137_4]
    ring
  have hdecomp : R137_4_3 - r137_4_3 = -P137_4 * (R137_4_4 - r137_4_4) + (Polynomial.X^0 * L137_4_3 - P137_4 * r137_4_4 - r137_4_3) := by
    simp only [R137_4_3]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_4 _) hw
private lemma h137_4_2 : Polynomial.X^20 ∣ R137_4_2 - r137_4_2 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^2 * L137_4_2 - P137_4 * r137_4_3 - r137_4_2) := by
    refine ⟨w137_4_2, ?_⟩
    simp only [w137_4_2, r137_4_3, r137_4_2, L137_4_2, P137_4]
    ring
  have hdecomp : R137_4_2 - r137_4_2 = -P137_4 * (R137_4_3 - r137_4_3) + (Polynomial.X^2 * L137_4_2 - P137_4 * r137_4_3 - r137_4_2) := by
    simp only [R137_4_2]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_3 _) hw
private lemma h137_4_1 : Polynomial.X^20 ∣ R137_4_1 - r137_4_1 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^6 * L137_4_1 - P137_4 * r137_4_2 - r137_4_1) := by
    refine ⟨w137_4_1, ?_⟩
    simp only [w137_4_1, r137_4_2, r137_4_1, L137_4_1, P137_4]
    ring
  have hdecomp : R137_4_1 - r137_4_1 = -P137_4 * (R137_4_2 - r137_4_2) + (Polynomial.X^6 * L137_4_1 - P137_4 * r137_4_2 - r137_4_1) := by
    simp only [R137_4_1]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_2 _) hw
private lemma h137_4_0 : Polynomial.X^20 ∣ R137_4_0 - r137_4_0 := by
  have hw : Polynomial.X^20 ∣ (Polynomial.X^12 * L137_4_0 - P137_4 * r137_4_1 - r137_4_0) := by
    refine ⟨w137_4_0, ?_⟩
    simp only [w137_4_0, r137_4_1, r137_4_0, L137_4_0, P137_4]
    ring
  have hdecomp : R137_4_0 - r137_4_0 = -P137_4 * (R137_4_1 - r137_4_1) + (Polynomial.X^12 * L137_4_0 - P137_4 * r137_4_1 - r137_4_0) := by
    simp only [R137_4_0]; ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_right h137_4_1 _) hw

private lemma h137_4_eval : ∀ q : ℝ, H137 q 4 8 (P137_4.eval q) = R137_4_0.eval q := by
  intro q
  have e0 : e137 4 0 = 12 := by decide
  have e1 : e137 4 1 = 6 := by decide
  have e2 : e137 4 2 = 2 := by decide
  have e3 : e137 4 3 = 0 := by decide
  have e4 : e137 4 4 = 0 := by decide
  have e5 : e137 4 5 = 2 := by decide
  have e6 : e137 4 6 = 6 := by decide
  have e7 : e137 4 7 = 12 := by decide
  simp only [H137, Finset.sum_range_succ, Finset.sum_range_zero,
    e0, e1, e2, e3, e4, e5, e6, e7, P137_4, R137_4_0, R137_4_1, R137_4_2, R137_4_3, R137_4_4, R137_4_5, R137_4_6, R137_4_7,
    L137_4_0, L137_4_1, L137_4_2, L137_4_3, L137_4_4, L137_4_5, L137_4_6, L137_4_7]
  norm_num [Finset.prod_range_succ, Finset.prod_Icc_succ_top]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 8 * ch13KInfRoot q 4 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 4 + (1 : ℝ) * q ^ 5 + (-2 : ℝ) * q ^ 6 + (4 : ℝ) * q ^ 7 + (-7 : ℝ) * q ^ 8 + (11 : ℝ) * q ^ 9 + (-17 : ℝ) * q ^ 10 + (27 : ℝ) * q ^ 11 + (-42 : ℝ) * q ^ 12 + (62 : ℝ) * q ^ 13 + (-91 : ℝ) * q ^ 14 + (138 : ℝ) * q ^ 15 + (-213 : ℝ) * q ^ 16 + (334 : ℝ) * q ^ 17 + (-549 : ℝ) * q ^ 18 + (957 : ℝ) * q ^ 19))
      (fun q : ℝ => q ^ 20) := by
  have hP0 : P137_4.eval 0 = 1 := by simp [P137_4]
  have hdiv : ∃ W : Polynomial ℝ, ∀ q, H137 q 4 8 (P137_4.eval q) = q^20 * W.eval q := by
    have h0' : Polynomial.X^20 ∣ R137_4_0 := by
      simpa [r137_4_0] using h137_4_0
    obtain ⟨W, hW⟩ := h0'
    refine ⟨W, ?_⟩
    intro q
    rw [h137_4_eval q, hW, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hmain : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => x137 q 4 - P137_4.eval q)
      (fun q : ℝ => q ^ 20) := by
    exact normalized_root_expansion 4 20 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) P137_4 hP0 hdiv
  have hfun : (fun q : ℝ => x137 q 4 - P137_4.eval q) =
      (fun q : ℝ => -q ^ 8 * ch13KInfRoot q 4 -
        ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 4 + (1 : ℝ) * q ^ 5 + (-2 : ℝ) * q ^ 6 + (4 : ℝ) * q ^ 7 + (-7 : ℝ) * q ^ 8 + (11 : ℝ) * q ^ 9 + (-17 : ℝ) * q ^ 10 + (27 : ℝ) * q ^ 11 + (-42 : ℝ) * q ^ 12 + (62 : ℝ) * q ^ 13 + (-91 : ℝ) * q ^ 14 + (138 : ℝ) * q ^ 15 + (-213 : ℝ) * q ^ 16 + (334 : ℝ) * q ^ 17 + (-549 : ℝ) * q ^ 18 + (957 : ℝ) * q ^ 19)) := by
    funext q
    simp only [x137, P137_4, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  rw [← hfun]
  exact hmain
