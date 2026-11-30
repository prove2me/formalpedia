-- Prove2me | solution 1 for SumsDifferences.CoupledForms.margFst_mirror
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:35:23.812734+00:00
-- url     : https://prove2.me/submissions/cbe07ade-11ce-43cc-b339-90c8b541d5ab

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_ac.hex_4c.Thm_SumsDifferences_CoupledForms_mirror_injective
public import Theorems.hex_b6.hex_f5.Thm_SumsDifferences_CoupledForms_negMap_single

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) : margFst (mirror Γ) = negMap (margSnd Γ) := by
  unfold margFst margSnd mirror
  rw [card_image_of_injective _ mirror_injective,
    Finset.sum_image (fun a _ b _ h => mirror_injective h), map_sum]
  exact Finset.sum_congr rfl fun q _ => (negMap_single _ _).symm
end SumsDifferences.CoupledForms
