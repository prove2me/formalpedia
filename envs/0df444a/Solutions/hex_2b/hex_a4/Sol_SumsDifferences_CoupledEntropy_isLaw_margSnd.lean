-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.isLaw_margSnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:16:59.508936+00:00
-- url     : https://prove2.me/submissions/a506b659-8f85-4a12-b526-9e74a8aba1c7

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_8c.hex_e4.Thm_SumsDifferences_CoupledEntropy_isLaw_of_pushWeight
public import Theorems.hex_6e.hex_ad.Thm_SumsDifferences_CoupledEntropy_pushWeight_snd_eq_margSnd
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
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : IsLaw (margSnd Γ) :=
  isLaw_of_pushWeight (fun _ _ => by positivity) (uniform_sum hΓ) (pushWeight_snd_eq_margSnd Γ)
end SumsDifferences.CoupledEntropy
