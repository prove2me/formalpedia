-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.ent_mul_eq_pushEntropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:11:03.682667+00:00
-- url     : https://prove2.me/submissions/8ab5c0d3-7e2a-4924-bed6-de8d133ab422

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_ef.hex_48.Thm_SumsDifferences_CoupledEntropy_pushWeight_mul

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (f g : AddMonoidAlgebra ℝ G) :
    ent (f * g) = pushEntropy (f.coeff.support ×ˢ g.coeff.support)
      (productLaw (⇑f.coeff) (⇑g.coeff)) (fun ω => ω.1 + ω.2) :=
  (pushEntropy_eq_ent (pushWeight_mul f g)).symm
end SumsDifferences.CoupledEntropy
