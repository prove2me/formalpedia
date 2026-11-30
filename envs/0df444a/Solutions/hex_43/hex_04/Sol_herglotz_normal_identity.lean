-- Prove2me | solution 1 for herglotz_normal_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:39.18646+00:00
-- url     : https://prove2.me/submissions/dce8996c-976d-4fc0-902b-ebd33f121da3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_cd.hex_92.Thm_fderiv_herglotzWave_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (a : CircFun) (z w : ℂ) :
    I * fderiv ℝ (herglotzWave k a) z w - fderiv ℝ (herglotzWave k a) z (-I * w) =
      k * w * herglotzVec k a z 0 := by
  rw [fderiv_herglotzWave_apply, fderiv_herglotzWave_apply]
  simp only [map_mul, map_neg, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring
