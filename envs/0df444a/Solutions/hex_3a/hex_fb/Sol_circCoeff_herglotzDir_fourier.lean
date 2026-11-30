-- Prove2me | solution 1 for circCoeff_herglotzDir_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:34:11.390898+00:00
-- url     : https://prove2.me/submissions/b9680da7-a0b0-44e0-9143-93f2a6e78ba9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_cb.hex_0c.Thm_circCoeff_mul_fourier


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (n j : ℤ) (z : ℂ) :
    circCoeff j (herglotzDir k (fourier n) z) = fbWave k (n - j) z := by
  have h : herglotzDir k (fourier n) z = herglotzDir k (fourier (n - j)) z * fourier j := by
    ext x
    simp only [herglotzDir, ContinuousMap.mul_apply]
    rw [show n = (n - j) + j by ring, fourier_add]
    simp only [sub_add_cancel]
    ring
  rw [h, circCoeff_mul_fourier, sub_self]
  rfl
