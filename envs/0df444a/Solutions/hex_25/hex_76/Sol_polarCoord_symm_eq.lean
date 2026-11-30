-- Prove2me | solution 1 for polarCoord_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:41.075269+00:00
-- url     : https://prove2.me/submissions/293e77dc-3632-478f-ae73-d6e2975b4698

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * cexp (p.2 * I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
