-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_f
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:43.819467+00:00
-- url     : https://prove2.me/submissions/2a247003-af34-4e69-b7f7-d15c44cff91f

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
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_f`

Title: Product-weighted H(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.12).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 5 1 3 q) (eulerF (q ^ 5) ^ 2 * (rrH q)) := by
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 5)
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp k hk) (hp 5 (by decide))
  have hG : rrG q = 1 / (P 1 * P 4) :=
    (entry_3_2_2_a q hq).2.2.2.2.2
  have hH : rrH q = 1 / (P 2 * P 3) :=
    (entry_3_2_2_b q hq).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]
    exact div_ne_zero one_ne_zero (mul_ne_zero (hP 1 (by decide)) (hP 4 (by decide)))
  · rw [hH]
    exact div_ne_zero one_ne_zero (mul_ne_zero (hP 2 (by decide)) (hP 3 (by decide)))
  have h3 : q ^ 3 ≠ 1 := by
    intro he
    have hh := hp 3 (by decide)
    rw [he, norm_one] at hh
    exact (lt_irrefl 1) hh
  have hd : 1 - q ^ 3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
  have h52 : q ^ 5 / q ^ 3 = q ^ 2 := by field_simp [hq0] <;> ring
  have h54 : q ^ 5 / q = q ^ 4 := by field_simp [hq0] <;> ring
  have h8 : q ^ 3 * q ^ 5 = q ^ 8 := by ring
  have h4 : q ^ 3 * q = q ^ 4 := by ring
  have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    (q ^ 3) (q ^ 5) q (pow_ne_zero _ hq0) (pow_ne_zero _ hq0) (hp 5 (by decide))
    (by rw [h8]; exact hp 8 (by decide)) (by rw [h52]; exact hp 2 (by decide))
    hq0 hq (by rw [h54]; exact hp 4 (by decide)) h3
  have hs : P 3 = (1 - q ^ 3) * P 8 := by
    have ht : RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5) =
        (1 - q ^ 3) * RNotes.qPochhammerInfinity (q ^ 3 * q ^ 5) (q ^ 5) := by
      simpa [RNotes.Upstream.finiteQPoch] using
        RNotes.qPochhammerInfinity_eq_finite_mul_shift (q ^ 3) (q ^ 5) (hp 5 (by decide)) 1
    rw [h8] at ht
    exact ht
  have hE : eulerF (q ^ 5) = P 5 := by
    unfold P eulerF
    first
    | rfl
    | simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
        pow_succ, mul_comm]
    | unfold RNotes.qPochhammerInfinity
      apply tprod_congr
      intro k
      simp [RNotes.qPochhammerFactor, pow_succ, mul_comm]
  have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      (q ^ 3) (q ^ 3 * q ^ 5) (q ^ 5) q =
      (1 - q ^ 3) * (eulerF (q ^ 5) ^ 2 * rrH q) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q ^ 3 * q ^ 5 / q ^ 3 = q ^ 5 by field_simp [hq0],
      show q ^ 5 / (q ^ 3 * q) = q ^ 1 by field_simp [hq0] <;> ring,
      show q ^ 3 * q ^ 5 / (q ^ 3 * q) = q ^ 4 by field_simp [hq0] <;> ring,
      h52, h4, h8, hH, hE]
    have hz1 : RNotes.qPochhammerInfinity q (q ^ 5) = P 1 := by
      show _ = RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5)
      rw [pow_one]
    rw [hz1]
    change P 5 * P 5 * P 4 * P 1 / (P 8 * P 2 * P 1 * P 4) =
      (1 - q ^ 3) * (P 5 ^ 2 * (1 / (P 2 * P 3)))
    rw [hs]
    field_simp [hd, hP 1 (by decide), hP 2 (by decide), hP 4 (by decide),
      hP 5 (by decide), hP 8 (by decide)] <;> ring
  rw [hv] at hK
  have h := hK.mul_left (1 - q ^ 3)⁻¹
  have hc (w : ℂ) : (1 - q ^ 3)⁻¹ * ((1 - q ^ 3) * w) = w := by
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [hc (eulerF (q ^ 5) ^ 2 * rrH q)] at h
  apply h.congr_fun
  intro n
  unfold ch04LambertTerm
  have hn (k : ℕ) : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by
    rw [zpow_mul, zpow_natCast]
  rw [zpow_add₀ hq0, hn 5, hn 1]
  simp only [zpow_natCast, pow_one, div_eq_mul_inv]
  rw [mul_comm ((q ^ 5) ^ n) (q ^ 3)]
  calc
    _ = ((1 - q ^ 3)⁻¹ * (1 - q ^ 3)) *
        (q ^ n * (1 - q ^ 3 * (q ^ 5) ^ n)⁻¹) := by
          rw [inv_mul_cancel₀ hd, one_mul]
    _ = _ := by ring
