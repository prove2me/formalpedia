-- Prove2me | Definitions.hex_a4.hex_87.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAllPoles
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAllPoles
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:50:28.442161+00:00
-- url     : https://prove2.me/theorems/a4879ac4-7a4b-5f7b-9c6e-e6c18742ecf5
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaAllPoles
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAllPoles` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAllPoles of the rnote repository at 10f18208.

import Definitions.hex_d7.hex_99.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_OrbitTransport
import Definitions.hex_db.hex_41.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ScalingDeriv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Every actual denominator zero is simple and is
cancelled by the actual numerator. No addition identity is assumed. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open RNotes.PartIII.Basic.QSeries

theorem thetaAddition_all_zeros212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hy : ∀ m : ℤ, y ≠ Q ^ m) (hz : ∀ m : ℤ, z ≠ Q ^ m)
    (hyz : ∀ m : ℤ, y * z ≠ Q ^ m) :
    ∀ x : ℂ, x ≠ 0 → thetaAdditionDenominator212 Q y z x = 0 →
      thetaAdditionNumerator212 Q y z x = 0 ∧
        deriv (thetaAdditionDenominator212 Q y z) x ≠ 0 := by
  let N := thetaAdditionNumerator212 Q y z
  let D := thetaAdditionDenominator212 Q y z
  let P : ℂ → Prop := fun x => D x = 0 ∧ deriv D x ≠ 0 ∧ N x = 0
  have hBy := thetaPair_ne_zero212 Q y hQ hQ0 hy0 hy
  have hBz := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hByz := thetaPair_ne_zero212 Q (y * z) hQ hQ0 (mul_ne_zero hy0 hz0) hyz
  have hE := RNotes.eulerPochhammerInfinity_ne_zero Q hQ
  have hDdiff : DifferentiableOn ℂ D {0}ᶜ :=
    thetaAdditionDenominator_differentiableOn212 Q y z hQ hy0 hz0
  have hDs : ∀ w : ℂ, w ≠ 0 → D (Q * w) = D w / (w ^ 2 * (y * z)) := by
    intro w hw
    simpa only [mul_assoc] using thetaAdditionDenominator_shift212 Q y z w hQ hQ0 hw hy0 hz0
  have hNs : ∀ w : ℂ, w ≠ 0 → N (Q * w) = N w / (w ^ 2 * (y * z)) := by
    intro w hw
    simpa only [mul_assoc] using thetaAdditionNumerator_shift212 Q y z w hQ hQ0 hw hy0 hz0
  have hstep (x : ℂ) (hx : x ≠ 0) : P (Q * x) ↔ P x := by
    have hd : x ^ 2 * (y * z) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hx) (mul_ne_zero hy0 hz0)
    have hQd : Q * x ^ 2 * (y * z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hQ0 (pow_ne_zero 2 hx)) (mul_ne_zero hy0 hz0)
    have hDz : D (Q * x) = 0 ↔ D x = 0 := by
      rw [hDs x hx]
      simp only [div_eq_zero_iff, hd, or_false]
    have hNz : N (Q * x) = 0 ↔ N x = 0 := by
      rw [hNs x hx]
      simp only [div_eq_zero_iff, hd, or_false]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hxD := hDz.mp h0
      refine ⟨hxD, ?_, hNz.mp h2⟩
      rw [scaling_deriv_at_zero212 D Q (y * z) x hQ0 (mul_ne_zero hy0 hz0)
        hx hDdiff hDs hxD] at h1
      intro h
      exact h1 (by rw [h, zero_div])
    · rintro ⟨h0, h1, h2⟩
      refine ⟨hDz.mpr h0, ?_, hNz.mpr h2⟩
      rw [scaling_deriv_at_zero212 D Q (y * z) x hQ0 (mul_ne_zero hy0 hz0)
        hx hDdiff hDs h0]
      exact div_ne_zero h1 hQd
  have hP1 : P 1 := by
    refine ⟨?_, ?_, thetaAdditionNumerator_one212 Q y z hQ⟩
    · simp [D, thetaAdditionDenominator212, thetaPair_one212 Q hQ]
    · change deriv (thetaAdditionDenominator212 Q y z) 1 ≠ 0
      rw [thetaAdditionDenominator_deriv_one212 Q y z hQ hy0 hz0]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (pow_ne_zero 2 hE)) hByz) hBy) hBz
  have hPc : P (y * z)⁻¹ := by
    refine ⟨?_, ?_, thetaAdditionNumerator_inv_mul212 Q y z hQ hQ0 hy0 hz0⟩
    · have hc : (y * z)⁻¹ * y * z = 1 := by field_simp [hy0, hz0]
      show thetaAdditionDenominator212 Q y z (y * z)⁻¹ = 0
      simp only [thetaAdditionDenominator212]
      rw [hc, thetaPair_one212 Q hQ]
      ring
    · change deriv (thetaAdditionDenominator212 Q y z) (y * z)⁻¹ ≠ 0
      rw [thetaAdditionDenominator_deriv_inv_mul212 Q y z hQ hQ0 hy0 hz0]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hE) hByz) hBy) hBz
  intro x hx hDx
  have hcases : thetaPair212 Q x = 0 ∨ thetaPair212 Q (x * y * z) = 0 := by
    simpa only [thetaAdditionDenominator212, mul_eq_zero, hBy, hBz, or_false] using hDx
  have hPx : P x := by
    rcases hcases with hzero | hzero
    · have hex : ∃ n : ℤ, x = Q ^ n := by
        by_contra hn
        push_neg at hn
        exact thetaPair_ne_zero212 Q x hQ hQ0 hx hn hzero
      obtain ⟨n, rfl⟩ := hex
      simpa only [mul_one] using
        (orbit_predicate_transport212 Q 1 hQ0 one_ne_zero P hstep n).mpr hP1
    · have hex : ∃ n : ℤ, x * y * z = Q ^ n := by
        by_contra hn
        push_neg at hn
        exact thetaPair_ne_zero212 Q (x * y * z) hQ hQ0
          (mul_ne_zero (mul_ne_zero hx hy0) hz0) hn hzero
      obtain ⟨n, hn⟩ := hex
      have hxrep : x = Q ^ n * (y * z)⁻¹ := by
        calc
          x = (x * y * z) / (y * z) := by field_simp [hy0, hz0]
          _ = Q ^ n / (y * z) := by rw [hn]
          _ = Q ^ n * (y * z)⁻¹ := div_eq_mul_inv _ _
      rw [hxrep]
      exact (orbit_predicate_transport212 Q (y * z)⁻¹ hQ0
        (inv_ne_zero (mul_ne_zero hy0 hz0)) P hstep n).mpr hPc
  exact ⟨hPx.2.2, hPx.2.1⟩

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


