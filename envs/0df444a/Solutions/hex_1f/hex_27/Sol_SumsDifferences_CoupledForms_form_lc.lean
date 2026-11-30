-- Prove2me | solution 1 for SumsDifferences.CoupledForms.form_lc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:26.267161+00:00
-- url     : https://prove2.me/submissions/3952ac62-3119-4d10-a350-4b2741c59d31

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_e8.hex_e5.Thm_SumsDifferences_CoupledForms_form_add
public import Theorems.hex_38.hex_54.Thm_SumsDifferences_CoupledForms_form_smul
public import Theorems.hex_bf.hex_56.Thm_SumsDifferences_CoupledForms_form_zero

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
theorem _root_.solution (m : List ℤ) (l : List V4) (q : (G × G) × (G × G)) :
    form (lc m l) q = lcv m (l.map fun c => form c q) := by
  induction m generalizing l with
  | nil => simp [lc, lcv, form_zero]
  | cons a m ih =>
    cases l with
    | nil => simp [lc, lcv, form_zero]
    | cons c l =>
      simp only [lc, lcv, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at ih ⊢
      rw [form_add, form_smul, ih]
end SumsDifferences.CoupledForms
