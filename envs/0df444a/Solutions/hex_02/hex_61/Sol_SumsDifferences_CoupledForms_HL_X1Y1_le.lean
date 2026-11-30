-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_X1Y1_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:50.091048+00:00
-- url     : https://prove2.me/submissions/ca7ae5c8-991f-4b55-b50b-ead33fdac435

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_55.hex_3f.Thm_SumsDifferences_CoupledForms_pw_sum
public import Theorems.hex_1a.hex_a9.Thm_SumsDifferences_CoupledForms_HL_single
public import Theorems.hex_14.hex_62.Thm_SumsDifferences_pushEntropy_le_log_card


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) {X Y : Finset G} (hXY : Γ ⊆ X ×ˢ Y) :
    HL Γ [(1, 1, 0, 0)] ≤ Real.log #(X + Y) := by
  rw [HL_single]
  refine pushEntropy_le_log_card (pw_nonneg Γ) (pw_sum hΓ) fun q hq => ?_
  have h1 := hXY (Finset.mem_product.mp hq).1
  simp only [form, one_smul, zero_smul, add_zero]
  exact Finset.add_mem_add (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h1).2
end SumsDifferences.CoupledForms
