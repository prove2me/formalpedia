-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_3_1_c1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T02:23:40.417201+00:00
-- url     : https://prove2.me/submissions/19d3c877-5c48-4d12-b418-bf9dec0b77e8

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_3_1_c1`

Title: Cubic fraction and phi at a cube root.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter11.Entry_11_3_2_Proof

private lemma e331c1_thetaPhi_zero : thetaPhi 0 = 1 := by
  unfold thetaPhi
  rw [tsum_eq_sum (s := ({0} : Finset ℤ))]
  · simp
  · intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    have hnat : n.natAbs ≠ 0 := by simpa using hn0
    exact zero_pow (pow_ne_zero 2 hnat)

private lemma e331c1_summable_thetaPhi (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    Summable (fun j : ℤ => x ^ (j.natAbs ^ 2)) := by
  have h := phi_summable hx0 hx
  refine h.congr ?_
  intro j
  have hcast : (j^2 : ℤ) = ((j.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [pow_two, pow_two]
    push_cast
    rw [← pow_two, ← pow_two, sq_abs]
  rw [hcast, zpow_natCast]

private lemma e331c1_phi_ne (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) : phi (-y) ≠ 0 := by
  rw [phi_eq_theta (-y) (neg_ne_zero.mpr hy0)]
  have hjtp := p71_jtpNeg y hy0 hy 1 1 (by norm_num)
  rw [show y^1 = y by ring, show y^(1+1) = y^2 by norm_num] at hjtp
  rw [hjtp]
  have hy2 : ‖y^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
  exact mul_ne_zero (mul_ne_zero (b331_qpi_ne_zero y (y^2) hy hy2)
    (b331_qpi_ne_zero y (y^2) hy hy2)) (b331_qpi_ne_zero (y^2) (y^2) hy2 hy2)

private lemma e331c1_summable_zero : Summable (fun j : ℤ => (0:ℂ) ^ (j.natAbs ^ 2)) := by
  refine summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) ?_
  intro j hj
  have hj0 : j ≠ 0 := by simpa using hj
  have hnat : j.natAbs ≠ 0 := by simpa using hj0
  exact zero_pow (pow_ne_zero 2 hnat)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter11.Entry_11_3_2_Proof
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03CubicConverges r) ∧
    ((thetaPhi (-(r ^ 9))) ≠ 0) ∧
    (Summable (fun j : ℤ => (-r) ^ (j.natAbs ^ 2))) ∧
    (Summable (fun j : ℤ => (-(r ^ 9)) ^ (j.natAbs ^ 2))) ∧
    (2 * ch03Cubic r = 1 - thetaPhi (-r) / thetaPhi (-(r ^ 9))) := by
  have hconv : ch03CubicConverges r := (entry_3_3_1_a r hr).1
  have hpow (y : ℂ) (hy : ‖y‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy hn
  have hr9 : ‖r^9‖ < 1 := hpow r hr 9 (by norm_num)
  have hthetaPhi_ne : thetaPhi (-(r^9)) ≠ 0 := by
    by_cases hr0 : r = 0
    · subst hr0
      simp [e331c1_thetaPhi_zero]
    · have hne : -(r^9) ≠ 0 := by
        intro h
        exact hr0 ((pow_eq_zero_iff (by norm_num : (9:ℕ) ≠ 0)).mp (neg_eq_zero.mp h))
      rw [p71_thetaPhi_eq]
      rw [← phi_eq_theta (-(r^9)) hne]
      exact e331c1_phi_ne (r^9) hr9 (pow_ne_zero 9 hr0)
  have hSum1 : Summable (fun j : ℤ => (-r) ^ (j.natAbs ^ 2)) := by
    by_cases hr0 : r = 0
    · subst hr0
      simpa using e331c1_summable_zero
    · exact e331c1_summable_thetaPhi (-r) (neg_ne_zero.mpr hr0) (by simpa using hr)
  have hSum2 : Summable (fun j : ℤ => (-(r^9)) ^ (j.natAbs ^ 2)) := by
    by_cases hr0 : r = 0
    · subst hr0
      simpa using e331c1_summable_zero
    · refine e331c1_summable_thetaPhi (-(r^9)) ?_ (by simpa using hr9)
      intro h
      exact hr0 ((pow_eq_zero_iff (by norm_num : (9:ℕ) ≠ 0)).mp (neg_eq_zero.mp h))
  have hmain : 2 * ch03Cubic r = 1 - thetaPhi (-r) / thetaPhi (-(r^9)) := by
    by_cases hr0 : r = 0
    · subst hr0
      simp [e331c1_thetaPhi_zero, ch03Cubic]
    · have hphi9_ne : phi (-(r^9)) ≠ 0 := e331c1_phi_ne (r^9) hr9 (pow_ne_zero 9 hr0)
      have hS1 : 1 - 2 * ch03Cubic r = phi (-r) / phi (-(r^9)) := by
        have hne : -r ≠ 0 := neg_ne_zero.mpr hr0
        have hrneg : ‖-r‖ < 1 := by simpa using hr
        have hphi := phi_three_dissection (-r) hne hrneg
        have hratio := S_ratio (-r) hne hrneg
        rw [show (-r)^9 = -r^9 by ring] at hphi hratio
        rw [show -((-r)^3) = r^3 by ring] at hratio
        rw [ch03Cubic_eq r hr]
        have hc : cubicS (-r) = phi (-r^9) * H (r^3) := by
          rw [← hratio]
          field_simp [hphi9_ne]
        rw [hc] at hphi
        rw [eq_div_iff hphi9_ne]
        rw [hphi]
        ring
      have ht1 : thetaPhi (-r) = phi (-r) := by
        exact (p71_thetaPhi_eq (-r)).trans (phi_eq_theta (-r) (neg_ne_zero.mpr hr0)).symm
      have ht2 : thetaPhi (-(r^9)) = phi (-(r^9)) := by
        exact (p71_thetaPhi_eq (-(r^9))).trans (phi_eq_theta (-(r^9)) (neg_ne_zero.mpr (pow_ne_zero 9 hr0))).symm
      rw [ht1, ht2]
      linear_combination -hS1
  exact ⟨hconv, hthetaPhi_ne, hSum1, hSum2, hmain⟩
