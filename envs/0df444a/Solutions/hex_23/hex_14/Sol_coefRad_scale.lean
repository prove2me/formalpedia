-- Prove2me | solution 1 for coefRad_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:53.068814+00:00
-- url     : https://prove2.me/submissions/6aaa413e-288a-4c22-b79a-21ecc5dac79e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7c.hex_c4.Thm_deriv_scale

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (s r : ℝ) :
    coefRad (fun z => G ((s : ℂ) * z)) k r = (s : ℂ) • coefRad G k (s * r) := by
  simp only [coefRad, deriv_scale, smul_add, smul_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, ofReal_mul]
