-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_15_10_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T09:15:15.384365+00:00
-- url     : https://prove2.me/submissions/a7b90119-7179-44e8-bcb0-dd09cdb3e632

import Definitions.hex_e5.hex_e9.Def_RNotes_P2M_PartI_theorem_15_10_2_b_aux
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c9.hex_9e.Def_RamanujanLostNotebook_PartI_ch15_ch15V6
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_15_10_2_b`

Title: Order-six incomplete elliptic integral b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Theorem 15.10.2, p. 365, eq. (15.10.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 2) * ch15F (t ^ 3) * ch15F (t ^ 6) / Real.sqrt t) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 2) * ch15F (t ^ 3) * ch15F (t ^ 6) / Real.sqrt t) = (1 / 2 : ℝ) * ch15Elliptic (3 / 4 : ℝ) 0
      (Real.arctan (4 * Real.sqrt (ch15V6 q))) := by
  have hder : ∀ x ∈ Set.Ioo 0 q, HasDerivAt G6 (P6 x / Real.sqrt x) x :=
    fun x hx => G6_deriv hx.1 (hx.2.trans hq1)
  have hint : IntervalIntegrable (fun x => P6 x / Real.sqrt x) volume 0 q := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq0.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg (G6_contOn hq1) hder
      (fun x hx => (div_pos (P6_pos hx.1 (hx.2.trans hq1)) (Real.sqrt_pos.2 hx.1)).le)
  refine ⟨?_, ?_⟩
  · convert hint using 1
    ext x
    rfl
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq0.le
      (G6_contOn hq1) hder hint
    have hG0 : G6 0 = 0 := by
      have h : th6 0 = 0 := by simp [th6, v6, ch15V6]
      simp [G6, h]
    rw [one_mul]
    change (∫ t in (0:ℝ)..q, P6 t / Real.sqrt t) = _
    rw [hftc, hG0, sub_zero]
    rfl
