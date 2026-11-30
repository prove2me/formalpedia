-- Prove2me | solution 1 for bilin_conformal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:34.153233+00:00
-- url     : https://prove2.me/submissions/3b179de6-5dee-4785-8804-2f3b7e079234

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hQ : Q 1 Complex.I = Q Complex.I 1) (a : ℂ) :
    Q a a + Q (Complex.I * a) (Complex.I * a) = ‖a‖ ^ 2 * (Q 1 1 + Q Complex.I Complex.I) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  set x := a.re
  set y := a.im
  have ha : a = x • (1 : ℂ) + y • Complex.I := by simp [x, y]
  have hIa : Complex.I * a = (-y) • (1 : ℂ) + x • Complex.I := by
    apply Complex.ext <;> simp [x, y]
  rw [hIa, ha]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hQ]
  ring
