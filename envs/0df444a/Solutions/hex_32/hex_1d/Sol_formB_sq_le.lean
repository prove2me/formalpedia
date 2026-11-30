-- Prove2me | solution 1 for formB_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:09.462367+00:00
-- url     : https://prove2.me/submissions/f9da5d7e-40ab-4256-927c-4e154d216e3f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e7.hex_37.Thm_formB_test_symm
public import Theorems.hex_b2.hex_7e.Thm_formB_self_nonneg
public import Theorems.hex_fb.hex_bc.Thm_formB_add_left
public import Theorems.hex_bb.hex_13.Thm_test_add
public import Theorems.hex_56.hex_99.Thm_sq_le_of_quadratic_nonneg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {p q : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : formB p q ^ 2 ≤ formB p p * formB q q := by
  refine sq_le_of_quadratic_nonneg (formB_self_nonneg hq) fun s => ?_
  have h := formB_self_nonneg (test_add hp hq s)
  rw [formB_add_left hp hq (test_add hp hq s), formB_test_symm hp (test_add hp hq s),
    formB_test_symm hq (test_add hp hq s), formB_add_left hp hq hp, formB_add_left hp hq hq,
    formB_test_symm hq hp] at h
  nlinarith [h]
