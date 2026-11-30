-- Prove2me | solution 1 for SumsDifferences.CoupledForms.pw_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:45:15.014414+00:00
-- url     : https://prove2.me/submissions/4a2a9dd9-2423-4dd3-b8ac-4491438330ba

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) : ∀ q ∈ Γ ×ˢ Γ, 0 ≤ pw Γ q :=
  productLaw_nonneg (fun _ _ => by positivity) (fun _ _ => by positivity)
end SumsDifferences.CoupledForms
