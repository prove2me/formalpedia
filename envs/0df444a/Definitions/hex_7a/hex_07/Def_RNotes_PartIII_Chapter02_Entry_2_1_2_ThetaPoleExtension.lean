-- Prove2me | Definitions.hex_7a.hex_07.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleExtension
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleExtension
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:46:14.736232+00:00
-- url     : https://prove2.me/theorems/7a07d040-7f1a-5268-9ec4-d2ab1d368455
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaPoleExtension
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaPoleExtension` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaPoleExtension of the rnote repository at 10f18208.

import Definitions.hex_79.hex_b9.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleNumerator
import Definitions.hex_5c.hex_6d.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QuotientExtension

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Both base theta-addition poles have local
holomorphic extensions. Q-orbit transport and global assembly remain. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology
open RNotes.PartIII.Basic.QSeries

noncomputable def thetaAdditionDenominator212 (Q y z x : ℂ) : ℂ :=
  thetaPair212 Q x * thetaPair212 Q (x * y * z) * thetaPair212 Q y * thetaPair212 Q z

theorem thetaAdditionDenominator_differentiableOn212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    DifferentiableOn ℂ (thetaAdditionDenominator212 Q y z) {0}ᶜ := by
  intro x hx
  have h1 := thetaPair_differentiableAt212 Q x hQ hx
  have h2 := (thetaPair_differentiableAt212 Q (x * y * z) hQ
    (mul_ne_zero (mul_ne_zero hx hy0) hz0)).comp x
      ((differentiableAt_id.mul_const y).mul_const z)
  exact (((h1.mul h2).mul_const (thetaPair212 Q y)).mul_const
    (thetaPair212 Q z)).differentiableWithinAt

theorem thetaAdditionDenominator_deriv_one212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    deriv (thetaAdditionDenominator212 Q y z) 1 =
      -(qPochhammerInf Q Q ^ 2) * thetaPair212 Q (y * z) *
        thetaPair212 Q y * thetaPair212 Q z := by
  have h1 := (thetaPair_differentiableAt212 Q 1 hQ one_ne_zero).hasDerivAt
  have hpoint : HasDerivAt (thetaPair212 Q)
      (deriv (thetaPair212 Q) (y * z)) (1 * y * z) := by
    simpa only [one_mul] using
      (thetaPair_differentiableAt212 Q (y * z) hQ (mul_ne_zero hy0 hz0)).hasDerivAt
  have h2 := hpoint.comp 1 (((hasDerivAt_id (1 : ℂ)).mul_const y).mul_const z)
  have h : HasDerivAt (fun x : ℂ => thetaPair212 Q x * thetaPair212 Q (x * y * z) *
      thetaPair212 Q y * thetaPair212 Q z) _ 1 :=
    ((h1.mul h2).mul_const (thetaPair212 Q y)).mul_const (thetaPair212 Q z)
  change deriv (fun x : ℂ => thetaPair212 Q x * thetaPair212 Q (x * y * z) *
    thetaPair212 Q y * thetaPair212 Q z) 1 = _
  rw [h.deriv, thetaPair_one212 Q hQ, thetaPair_deriv_one212 Q hQ]
  simp only [Function.comp_apply, id, one_mul, zero_mul, add_zero]

theorem thetaAddition_extension_one212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hy : ∀ m : ℤ, y ≠ Q ^ m) (hz : ∀ m : ℤ, z ≠ Q ^ m)
    (hyz : ∀ m : ℤ, y * z ≠ Q ^ m) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 1 ∧
      h =ᶠ[𝓝[≠] (1 : ℂ)] (fun x =>
        thetaAdditionNumerator212 Q y z x / thetaAdditionDenominator212 Q y z x) := by
  apply simple_quotient_extension212 _ _ {0}ᶜ 1 isOpen_compl_singleton one_ne_zero
    (thetaAdditionNumerator_differentiableOn212 Q y z hQ hy0 hz0)
    (thetaAdditionDenominator_differentiableOn212 Q y z hQ hy0 hz0)
    (thetaAdditionNumerator_one212 Q y z hQ)
  · simp [thetaAdditionDenominator212, thetaPair_one212 Q hQ]
  · rw [thetaAdditionDenominator_deriv_one212 Q y z hQ hy0 hz0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 2 (RNotes.eulerPochhammerInfinity_ne_zero Q hQ)))
      (thetaPair_ne_zero212 Q (y * z) hQ hQ0 (mul_ne_zero hy0 hz0) hyz))
      (thetaPair_ne_zero212 Q y hQ hQ0 hy0 hy))
      (thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz)

theorem thetaAdditionDenominator_deriv_inv_mul212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    deriv (thetaAdditionDenominator212 Q y z) (y * z)⁻¹ =
      qPochhammerInf Q Q ^ 2 * thetaPair212 Q (y * z) *
        thetaPair212 Q y * thetaPair212 Q z := by
  have hc0 : (y * z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hy0 hz0)
  have hxyz : (y * z)⁻¹ * y * z = 1 := by field_simp [hy0, hz0]
  have h1 := (thetaPair_differentiableAt212 Q (y * z)⁻¹ hQ hc0).hasDerivAt
  have hpoint : HasDerivAt (thetaPair212 Q)
      (deriv (thetaPair212 Q) 1) ((y * z)⁻¹ * y * z) := by
    simpa only [hxyz] using
      (thetaPair_differentiableAt212 Q 1 hQ one_ne_zero).hasDerivAt
  have h2 := hpoint.comp (y * z)⁻¹
    (((hasDerivAt_id ((y * z)⁻¹ : ℂ)).mul_const y).mul_const z)
  have h : HasDerivAt (fun x : ℂ => thetaPair212 Q x * thetaPair212 Q (x * y * z) *
      thetaPair212 Q y * thetaPair212 Q z) _ (y * z)⁻¹ :=
    ((h1.mul h2).mul_const (thetaPair212 Q y)).mul_const (thetaPair212 Q z)
  change deriv (fun x : ℂ => thetaPair212 Q x * thetaPair212 Q (x * y * z) *
    thetaPair212 Q y * thetaPair212 Q z) (y * z)⁻¹ = _
  rw [h.deriv]
  simp only [Function.comp_apply, id]
  rw [hxyz, thetaPair_one212 Q hQ, thetaPair_deriv_one212 Q hQ,
    thetaPair_inv212 Q (y * z) hQ hQ0 (mul_ne_zero hy0 hz0)]
  simp only [one_mul, mul_zero, zero_add]
  field_simp [hy0, hz0]
  try ring

theorem thetaAddition_extension_inv_mul212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hy : ∀ m : ℤ, y ≠ Q ^ m) (hz : ∀ m : ℤ, z ≠ Q ^ m)
    (hyz : ∀ m : ℤ, y * z ≠ Q ^ m) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (y * z)⁻¹ ∧
      h =ᶠ[𝓝[≠] (y * z)⁻¹] (fun x =>
        thetaAdditionNumerator212 Q y z x / thetaAdditionDenominator212 Q y z x) := by
  apply simple_quotient_extension212 _ _ {0}ᶜ (y * z)⁻¹ isOpen_compl_singleton
    (inv_ne_zero (mul_ne_zero hy0 hz0))
    (thetaAdditionNumerator_differentiableOn212 Q y z hQ hy0 hz0)
    (thetaAdditionDenominator_differentiableOn212 Q y z hQ hy0 hz0)
    (thetaAdditionNumerator_inv_mul212 Q y z hQ hQ0 hy0 hz0)
  · have hxyz : (y * z)⁻¹ * y * z = 1 := by field_simp [hy0, hz0]
    simp only [thetaAdditionDenominator212]
    rw [hxyz, thetaPair_one212 Q hQ]
    ring
  · rw [thetaAdditionDenominator_deriv_inv_mul212 Q y z hQ hQ0 hy0 hz0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (RNotes.eulerPochhammerInfinity_ne_zero Q hQ))
      (thetaPair_ne_zero212 Q (y * z) hQ hQ0 (mul_ne_zero hy0 hz0) hyz))
      (thetaPair_ne_zero212 Q y hQ hQ0 hy0 hy))
      (thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz)

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


