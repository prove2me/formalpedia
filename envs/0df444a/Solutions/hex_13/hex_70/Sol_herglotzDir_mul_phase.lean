-- Prove2me | solution 1 for herglotzDir_mul_phase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:23:57.402764+00:00
-- url     : https://prove2.me/submissions/ebb491b8-79ac-415e-b80f-b85ef93dfec2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_88.hex_03.Thm_herglotzPhase_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (a : CircFun) (z w : ℂ) :
    herglotzDir k a z * herglotzPhase k w = (-(I * k / 2)) •
      (w • (herglotzDir k a z * fourier (-1)) + conj w • (herglotzDir k a z * fourier 1)) := by
  rw [herglotzPhase_apply, mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm]
