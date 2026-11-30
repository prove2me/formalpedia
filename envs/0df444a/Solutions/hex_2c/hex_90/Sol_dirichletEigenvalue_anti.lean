-- Prove2me | solution 1 for dirichletEigenvalue_anti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:14.456306+00:00
-- url     : https://prove2.me/submissions/174e5ffb-c393-465c-bff5-ea1c0cf8c577

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2d.hex_30.Thm_testFunctions_mono

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
theorem _root_.solution {Ω Ω' : Set ℂ} (h : Ω ⊆ Ω') (j : ℕ) :
    dirichletEigenvalue Ω' j ≤ dirichletEigenvalue Ω j := by
  unfold dirichletEigenvalue
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hj => ?_
  exact iInf_le_of_le V (iInf_le_of_le (hV.trans (testFunctions_mono h)) (iInf_le_of_le hj le_rfl))
