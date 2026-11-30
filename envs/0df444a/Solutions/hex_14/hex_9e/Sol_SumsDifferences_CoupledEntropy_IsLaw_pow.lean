-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.IsLaw.pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:38.777203+00:00
-- url     : https://prove2.me/submissions/514e9421-1597-4e9a-aba7-d60562abccca

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_bb.hex_0e.Thm_SumsDifferences_CoupledEntropy_IsLaw_mul
public import Theorems.hex_2f.hex_49.Thm_SumsDifferences_CoupledEntropy_isLaw_one

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
namespace IsLaw
theorem _root_.solution {f : AddMonoidAlgebra ℝ G} (hf : IsLaw f) (n : ℕ) : IsLaw (f ^ n) := by
  induction n with
  | zero => simpa using (isLaw_one (G := G))
  | succ n ih => rw [pow_succ]; exact ih.mul hf
end IsLaw
end SumsDifferences.CoupledEntropy
