-- Prove2me | solution 1 for FD1D.bellman_nonpositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:59.792212+00:00
-- url     : https://prove2.me/submissions/9605df1f-b1f5-4ba0-8310-d4a59a4bbfd1

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_a6.hex_7c.Thm_FD1D_d_nonnegative

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {h r y : ℝ}
    (hh : 0 ≤ h) (hr : r ≤ 1 / 2)
    (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hry : r ≤ y) :
    B h (h * r) y ≤ 0 := by
  have hfirst : h * r - y * h ≤ 0 := by
    rw [show h * r - y * h = h * (r - y) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hry)
  have hcoefficient : 0 ≤ 2 - r - (3 / 2 : ℝ) * y := by
    linarith
  have hsecond :
      0 ≤ 2 * h - h * r - (3 / 2 : ℝ) * y * h := by
    rw [show 2 * h - h * r - (3 / 2 : ℝ) * y * h =
      h * (2 - r - (3 / 2 : ℝ) * y) by ring]
    exact mul_nonneg hh hcoefficient
  unfold B
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (d_nonnegative _hy0) hfirst) hsecond
end FD1D
