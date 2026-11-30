-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.ent_eq_pushEntropy_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:00:52.372664+00:00
-- url     : https://prove2.me/submissions/3db23539-3185-44b5-997b-9efd592f75b0

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_13.hex_c0.Thm_SumsDifferences_CoupledEntropy_pushWeight_support_id

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (f : AddMonoidAlgebra ℝ G) :
    ent f = pushEntropy f.coeff.support (⇑f.coeff) id :=
  (pushEntropy_eq_ent (pushWeight_support_id f)).symm
end SumsDifferences.CoupledEntropy
