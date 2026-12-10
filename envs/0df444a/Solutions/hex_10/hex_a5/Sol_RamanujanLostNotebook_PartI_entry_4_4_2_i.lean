-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_i
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:46.325902+00:00
-- url     : https://prove2.me/submissions/a3895acd-424a-41bc-b3d2-c24973cada3d

import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Theorems.hex_09.hex_6a.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_a
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Theorems.hex_22.hex_07.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_b
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_i`

Title: Product-weighted G(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.15).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 10 4 1 q) (eulerF (q ^ 5) ^ 2 * (rrG q)) := by
  have hG := entry_3_2_2_a q hq
  have hH := entry_3_2_2_b q hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hG.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hG.2.1
  · rw [hH.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hH.2.1
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 10)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp k hk) (hp 10 (by decide))
  have hsplit (k : ℕ) :
      qPochInf (q ^ k) (q ^ 5) = P k * P (k + 5) := by
    change RNotes.qPochhammerInfinity (q ^ k) (q ^ 5) = _
    have hs := RNotes.qPochhammerInfinity_even_odd (q ^ k) (q ^ 5) (hp 5 (by decide))
    simpa only [P, pow_add, ← pow_mul] using hs
  have hE : eulerF (q ^ 5) = P 5 * P 10 := hsplit 5
  have hGprod : rrG q = 1 / ((P 1 * P 6) * (P 4 * P 9)) := by
    rw [hG.2.2.2.2.2, hsplit 1, hsplit 4]
  have hq1 : q ≠ 1 := by
    intro he
    have hlt := hp 1 (by decide)
    simp [he] at hlt
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h11 : q * q ^ 10 = q ^ 11 := by ring
  have h5 : q * q ^ 4 = q ^ 5 := by ring
  have h9 : q ^ 10 / q = q ^ 9 := by field_simp [hq0] <;> ring
  have h6 : q ^ 10 / q ^ 4 = q ^ 6 := by field_simp [hq0] <;> ring
  have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    q (q ^ 10) (q ^ 4) hq0 (pow_ne_zero _ hq0) (hp 10 (by decide))
    (by rw [h11]; exact hp 11 (by decide)) (by rw [h9]; exact hp 9 (by decide))
    (pow_ne_zero _ hq0) (hp 4 (by decide)) (by rw [h6]; exact hp 6 (by decide)) hq1
  have hshift : P 1 = (1 - q) * P 11 := by
    simp only [P, ← h11]
    simpa [RNotes.Upstream.finiteQPoch, pow_one] using
      RNotes.qPochhammerInfinity_eq_finite_mul_shift q (q ^ 10) (hp 10 (by decide)) 1
  have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      q (q * q ^ 10) (q ^ 10) (q ^ 4) =
      (1 - q) * (eulerF (q ^ 5) ^ 2 * rrG q) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q * q ^ 10 / q = q ^ 10 by field_simp [hq0],
      show q ^ 10 / (q * q ^ 4) = q ^ 5 by field_simp [hq0] <;> ring,
      show q * q ^ 10 / (q * q ^ 4) = q ^ 6 by field_simp [hq0] <;> ring,
      h9, h5, h11, hGprod, hE]
    change P 10 * P 10 * P 5 * P 5 / (P 11 * P 9 * P 4 * P 6) =
      (1 - q) * ((P 5 * P 10) ^ 2 * (1 / ((P 1 * P 6) * (P 4 * P 9))))
    rw [hshift]
    field_simp [hd, hP 1 (by decide), hP 4 (by decide), hP 5 (by decide), hP 6 (by decide),
      hP 9 (by decide), hP 10 (by decide), hP 11 (by decide)] <;> ring
  rw [hv] at hK
  have h := hK.mul_left (1 - q)⁻¹
  have hc (w : ℂ) : (1 - q)⁻¹ * ((1 - q) * w) = w := by
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [hc (eulerF (q ^ 5) ^ 2 * rrG q)] at h
  apply h.congr_fun
  intro n
  unfold ch04LambertTerm
  have hn (k : ℕ) : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by
    rw [zpow_mul, zpow_natCast]
  rw [zpow_add₀ hq0, hn 10, hn 4]
  simp only [zpow_natCast, pow_one, div_eq_mul_inv]
  rw [mul_comm ((q ^ 10) ^ n) q]
  calc
    _ = ((1 - q)⁻¹ * (1 - q)) *
        ((q ^ 4) ^ n * (1 - q * (q ^ 10) ^ n)⁻¹) := by
          rw [inv_mul_cancel₀ hd, one_mul]
    _ = _ := by ring
