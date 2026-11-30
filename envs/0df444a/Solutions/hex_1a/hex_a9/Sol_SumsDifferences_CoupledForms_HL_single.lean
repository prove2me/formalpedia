-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:40.772841+00:00
-- url     : https://prove2.me/submissions/33cbcb4f-def2-4eff-a6c3-8799bbe74293

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (c : V4) :
    HL Γ [c] = pushEntropy (Γ ×ˢ Γ) (pw Γ) (form c) :=
  pushEntropy_eq_of_comp (pw_nonneg Γ) (fun y => y.headD 0) (fun x => [x])
    (fun _ _ => rfl) (fun _ _ => rfl)
end SumsDifferences.CoupledForms
