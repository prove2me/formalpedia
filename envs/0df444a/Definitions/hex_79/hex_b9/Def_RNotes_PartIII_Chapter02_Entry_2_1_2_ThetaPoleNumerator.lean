-- Prove2me | Definitions.hex_79.hex_b9.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleNumerator
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleNumerator
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:44:26.270647+00:00
-- url     : https://prove2.me/theorems/79b93dfd-8ec5-5704-98d4-801a570765fa
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaPoleNumerator
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaPoleNumerator` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaPoleNumerator of the rnote repository at 10f18208.

import Definitions.hex_ce.hex_68.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_WatsonProductFinitePart
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Explicit cancellation of the two base pole numerators.
The final globally extended addition identity is not assumed or claimed. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology
open RNotes.PartIII.Basic.QSeries

theorem thetaPair_one212 (Q : ℂ) (hQ : ‖Q‖ < 1) : thetaPair212 Q 1 = 0 := by
  rw [thetaPair_head212 Q 1 hQ]
  simp

theorem thetaPair_deriv_one212 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    deriv (thetaPair212 Q) 1 = -(qPochhammerInf Q Q ^ 2) := by
  have h : HasDerivAt (fun s : ℂ => (1 - s) * pochSym212 Q s)
      ((0 - 1) * pochSym212 Q 1 + (1 - 1) * 0) 1 :=
    ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).mul
      (pochSym_hasDerivAt_zero212 Q hQ)
  have he : thetaPair212 Q =ᶠ[𝓝 (1 : ℂ)]
      (fun s : ℂ => (1 - s) * pochSym212 Q s) :=
    Eventually.of_forall (fun s => thetaPair_head212 Q s hQ)
  rw [he.deriv_eq, h.deriv]
  simp only [pochSym212, mul_one, div_one, sub_self, zero_mul, add_zero]
  ring

theorem thetaPair_inv212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) : thetaPair212 Q z⁻¹ = -thetaPair212 Q z / z := by
  have hs := thetaPair_shift212 Q z⁻¹ hQ hQ0 (inv_ne_zero hz0)
  rw [show Q * z⁻¹ = Q / z by ring, thetaPair_reflect212 Q z hQ0 hz0] at hs
  have hs' : thetaPair212 Q z = -thetaPair212 Q z⁻¹ * z := by
    simpa only [div_inv_eq_mul] using hs
  apply (eq_div_iff hz0).mpr
  linear_combination hs'

noncomputable def thetaAdditionNumerator212 (Q y z x : ℂ) : ℂ :=
  (1 + thetaLog212 Q y + thetaLog212 Q z) * thetaPair212 Q x *
      thetaPair212 Q (x * y * z) * thetaPair212 Q y * thetaPair212 Q z -
    x * deriv (thetaPair212 Q) x * thetaPair212 Q (x * y * z) *
      thetaPair212 Q y * thetaPair212 Q z +
    (x * y * z) * deriv (thetaPair212 Q) (x * y * z) * thetaPair212 Q x *
      thetaPair212 Q y * thetaPair212 Q z -
    qPochhammerInf Q Q ^ 2 * thetaPair212 Q (x * y) *
      thetaPair212 Q (x * z) * thetaPair212 Q (y * z)

theorem thetaAdditionNumerator_one212 (Q y z : ℂ) (hQ : ‖Q‖ < 1) :
    thetaAdditionNumerator212 Q y z 1 = 0 := by
  simp only [thetaAdditionNumerator212, thetaPair_one212 Q hQ,
    thetaPair_deriv_one212 Q hQ, one_mul, mul_zero, zero_mul, zero_sub, add_zero]
  ring

theorem thetaAdditionNumerator_inv_mul212 (Q y z : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    thetaAdditionNumerator212 Q y z (y * z)⁻¹ = 0 := by
  have hxyz : (y * z)⁻¹ * y * z = 1 := by field_simp [hy0, hz0]
  have hxy : (y * z)⁻¹ * y = z⁻¹ := by field_simp [hy0, hz0]
  have hxz : (y * z)⁻¹ * z = y⁻¹ := by field_simp [hy0, hz0]
  simp only [thetaAdditionNumerator212]
  rw [hxyz, hxy, hxz]
  simp only [thetaPair_one212 Q hQ, thetaPair_deriv_one212 Q hQ,
    thetaPair_inv212 Q (y * z) hQ hQ0 (mul_ne_zero hy0 hz0),
    thetaPair_inv212 Q y hQ hQ0 hy0, thetaPair_inv212 Q z hQ hQ0 hz0,
    mul_zero, zero_mul, sub_zero, zero_add, one_mul]
  field_simp [hy0, hz0]
  ring

theorem thetaAdditionNumerator_differentiableOn212 (Q y z : ℂ)
    (hQ : ‖Q‖ < 1) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    DifferentiableOn ℂ (thetaAdditionNumerator212 Q y z) {0}ᶜ := by
  have hB : DifferentiableOn ℂ (thetaPair212 Q) {0}ᶜ := by
    intro x hx
    exact (thetaPair_differentiableAt212 Q x hQ hx).differentiableWithinAt
  have hDB := hB.deriv isOpen_compl_singleton
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hxyz0 : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hy0) hz0
  have hBx := thetaPair_differentiableAt212 Q x hQ hx0
  have hD : DifferentiableAt ℂ (deriv (thetaPair212 Q)) x :=
    hDB.differentiableAt (isOpen_compl_singleton.mem_nhds hx0)
  have hxyz : DifferentiableAt ℂ (fun w : ℂ => w * y * z) x :=
    (differentiableAt_id.mul_const y).mul_const z
  have hBxyz := (thetaPair_differentiableAt212 Q (x * y * z) hQ hxyz0).comp x hxyz
  have hDxyz := (hDB.differentiableAt
    (isOpen_compl_singleton.mem_nhds hxyz0)).comp x hxyz
  have hBxy := (thetaPair_differentiableAt212 Q (x * y) hQ
    (mul_ne_zero hx0 hy0)).comp x (differentiableAt_id.mul_const y)
  have hBxz := (thetaPair_differentiableAt212 Q (x * z) hQ
    (mul_ne_zero hx0 hz0)).comp x (differentiableAt_id.mul_const z)
  have h1 := (((hBx.const_mul (1 + thetaLog212 Q y + thetaLog212 Q z)).mul hBxyz).mul_const (thetaPair212 Q y)).mul_const (thetaPair212 Q z)
  have h2 := ((((differentiableAt_id.mul hD).mul hBxyz).mul_const (thetaPair212 Q y)).mul_const (thetaPair212 Q z))
  have h3 := ((((hxyz.mul hDxyz).mul hBx).mul_const (thetaPair212 Q y)).mul_const (thetaPair212 Q z))
  have h4 := ((hBxy.const_mul (qPochhammerInf Q Q ^ 2)).mul hBxz).mul_const (thetaPair212 Q (y * z))
  exact (((h1.sub h2).add h3).sub h4).differentiableWithinAt

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


