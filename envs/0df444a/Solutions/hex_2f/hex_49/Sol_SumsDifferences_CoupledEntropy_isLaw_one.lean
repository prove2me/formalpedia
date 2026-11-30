-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.isLaw_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:43.133559+00:00
-- url     : https://prove2.me/submissions/8915e267-2d62-43ad-81e5-8a9f111fb58c

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution : IsLaw (1 : AddMonoidAlgebra ℝ G) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
    simp
end SumsDifferences.CoupledEntropy
