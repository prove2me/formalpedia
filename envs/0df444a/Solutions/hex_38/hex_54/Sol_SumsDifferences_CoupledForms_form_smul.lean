-- Prove2me | solution 1 for SumsDifferences.CoupledForms.form_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:06.04762+00:00
-- url     : https://prove2.me/submissions/f7f95a86-4aa7-426c-9fd4-58d2cda8d09a

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (a : ℤ) (c : V4) (q : (G × G) × (G × G)) : form (a • c) q = a • form c q := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]
end SumsDifferences.CoupledForms
