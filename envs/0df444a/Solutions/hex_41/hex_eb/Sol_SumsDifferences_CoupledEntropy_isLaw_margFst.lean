-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.isLaw_margFst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:33.852169+00:00
-- url     : https://prove2.me/submissions/68c498e2-f9c0-4216-a025-fab0c62b1722

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_8c.hex_e4.Thm_SumsDifferences_CoupledEntropy_isLaw_of_pushWeight
public import Theorems.hex_09.hex_54.Thm_SumsDifferences_CoupledEntropy_pushWeight_fst_eq_margFst
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : IsLaw (margFst Γ) :=
  isLaw_of_pushWeight (fun _ _ => by positivity) (uniform_sum hΓ) (pushWeight_fst_eq_margFst Γ)
end SumsDifferences.CoupledEntropy
