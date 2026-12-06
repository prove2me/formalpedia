-- Prove2me | Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:51:09.913986+00:00
-- url     : https://prove2.me/theorems/04ecb70f-404f-5936-90f6-cdaa6b69174b
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaAddition
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAddition` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAddition of the rnote repository at 10f18208.

import Definitions.hex_a4.hex_87.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAllPoles
import Definitions.hex_71.hex_c0.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAdditionShift
import Definitions.hex_35.hex_1f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Full theta logarithmic addition candidate, obtained
from the actual cleared numerator, its simple pole cancellations, and Q-periodic
holomorphic constancy. No addition or gASD duplication premise is assumed. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology
open RNotes.PartIII.Basic.QSeries

theorem orbit_avoid_inv212 (Q y : ℂ) (hy0 : y ≠ 0)
    (hy : ∀ m : ℤ, y ≠ Q ^ m) : ∀ m : ℤ, y⁻¹ ≠ Q ^ m := by
  intro m hm
  apply hy (-m)
  rw [zpow_neg, ← hm, inv_inv]

theorem thetaLog_inv212 (Q y : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hy0 : y ≠ 0) (hy : ∀ m : ℤ, y ≠ Q ^ m) :
    thetaLog212 Q y⁻¹ = -1 - thetaLog212 Q y := by
  have h := thetaLog_shift212 Q y⁻¹ hQ hQ0 (inv_ne_zero hy0)
    (orbit_avoid_inv212 Q y hy0 hy)
  rw [show Q * y⁻¹ = Q / y by ring, thetaLog_reflect212 Q y hQ hQ0 hy0] at h
  linear_combination -h

theorem thetaAdditionDefect_at_inv212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy0 : y ≠ 0)
    (hy : ∀ m : ℤ, y ≠ Q ^ m) : thetaAdditionDefect212 Q y z y⁻¹ = 0 := by
  simp only [thetaAdditionDefect212, inv_mul_cancel₀ hy0, one_mul,
    thetaPair_one212 Q hQ, mul_zero, zero_mul, zero_div, sub_zero,
    thetaLog_inv212 Q y hQ hQ0 hy0 hy]
  ring

theorem thetaAdditionDefect_zero212 (Q y z x : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q ^ m) (hy : ∀ m : ℤ, y ≠ Q ^ m)
    (hz : ∀ m : ℤ, z ≠ Q ^ m) (hyz : ∀ m : ℤ, y * z ≠ Q ^ m)
    (hxyz : ∀ m : ℤ, x * y * z ≠ Q ^ m) :
    thetaAdditionDefect212 Q y z x = 0 := by
  let N := thetaAdditionNumerator212 Q y z
  let D := thetaAdditionDenominator212 Q y z
  let F := regularizedQuotient212 N D
  have hN : DifferentiableOn ℂ N {0}ᶜ :=
    thetaAdditionNumerator_differentiableOn212 Q y z hQ hy0 hz0
  have hD : DifferentiableOn ℂ D {0}ᶜ :=
    thetaAdditionDenominator_differentiableOn212 Q y z hQ hy0 hz0
  have hzeros : ∀ w ∈ ({0}ᶜ : Set ℂ), D w = 0 → N w = 0 ∧ deriv D w ≠ 0 :=
    thetaAddition_all_zeros212 Q y z hQ hQ0 hy0 hz0 hy hz hyz
  have hF : DifferentiableOn ℂ F {0}ᶜ :=
    regularizedQuotient_differentiableOn212 N D {0}ᶜ isOpen_compl_singleton hN hD hzeros
  have hNs : ∀ w : ℂ, w ≠ 0 → N (Q * w) = N w / (w ^ 2 * (y * z)) := by
    intro w hw
    simpa only [mul_assoc] using thetaAdditionNumerator_shift212 Q y z w hQ hQ0 hw hy0 hz0
  have hDs : ∀ w : ℂ, w ≠ 0 → D (Q * w) = D w / (w ^ 2 * (y * z)) := by
    intro w hw
    simpa only [mul_assoc] using thetaAdditionDenominator_shift212 Q y z w hQ hQ0 hw hy0 hz0
  have hp (w : ℂ) (hw : w ≠ 0) : F (Q * w) = F w :=
    regularizedQuotient_scaling212 N D Q (y * z) w hQ0 (mul_ne_zero hy0 hz0)
      hw hN hD hNs hDs (hzeros w hw)
  obtain ⟨c, hc⟩ := qperiodic_holomorphic_const212 Q hQ hQ0 F
    (fun w hw => hF.differentiableAt (isOpen_compl_singleton.mem_nhds hw)) hp
  have hBy := thetaPair_ne_zero212 Q y hQ hQ0 hy0 hy
  have hBz := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hBi := thetaPair_ne_zero212 Q y⁻¹ hQ hQ0 (inv_ne_zero hy0)
    (orbit_avoid_inv212 Q y hy0 hy)
  have hDi : D y⁻¹ ≠ 0 := by
    dsimp [D, thetaAdditionDenominator212]
    rw [inv_mul_cancel₀ hy0, one_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hBi hBz) hBy) hBz
  have hFi : F y⁻¹ = 0 := by
    change regularizedQuotient212 N D y⁻¹ = 0
    rw [regularizedQuotient212, if_neg hDi]
    have h := thetaAdditionDefect_eq_quotient212 Q y z y⁻¹ hBi hBy hBz
      (by simpa only [inv_mul_cancel₀ hy0, one_mul] using hBz)
    show thetaAdditionNumerator212 Q y z y⁻¹ /
      (thetaPair212 Q y⁻¹ * thetaPair212 Q (y⁻¹ * y * z) * thetaPair212 Q y * thetaPair212 Q z) = 0
    rw [← h, thetaAdditionDefect_at_inv212 Q y z hQ hQ0 hy0 hy]
  have hc0 : c = 0 := (hc y⁻¹ (inv_ne_zero hy0)).symm.trans hFi
  have hBx := thetaPair_ne_zero212 Q x hQ hQ0 hx0 hx
  have hBxyz := thetaPair_ne_zero212 Q (x * y * z) hQ hQ0
    (mul_ne_zero (mul_ne_zero hx0 hy0) hz0) hxyz
  have hDx : D x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hBx hBxyz) hBy) hBz
  have hxF : F x = 0 := (hc x hx0).trans hc0
  rw [thetaAdditionDefect_eq_quotient212 Q y z x hBx hBy hBz hBxyz]
  have hxF' : regularizedQuotient212 N D x = 0 := hxF
  simp only [regularizedQuotient212, N, D, thetaAdditionDenominator212] at hxF'
  split_ifs at hxF' with hcond
  · exact absurd hcond hDx
  · exact hxF'

theorem theta_addition212 (Q x y z : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q ^ m) (hy : ∀ m : ℤ, y ≠ Q ^ m)
    (hz : ∀ m : ℤ, z ≠ Q ^ m) (hyz : ∀ m : ℤ, y * z ≠ Q ^ m)
    (hxyz : ∀ m : ℤ, x * y * z ≠ Q ^ m) :
    1 + thetaLog212 Q x + thetaLog212 Q y + thetaLog212 Q z -
      thetaLog212 Q (x * y * z) =
      qPochhammerInf Q Q ^ 2 * thetaPair212 Q (x * y) * thetaPair212 Q (x * z) *
        thetaPair212 Q (y * z) /
        (thetaPair212 Q x * thetaPair212 Q y * thetaPair212 Q z *
          thetaPair212 Q (x * y * z)) := by
  exact sub_eq_zero.mp (thetaAdditionDefect_zero212 Q y z x hQ hQ0
    hx0 hy0 hz0 hx hy hz hyz hxyz)

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


