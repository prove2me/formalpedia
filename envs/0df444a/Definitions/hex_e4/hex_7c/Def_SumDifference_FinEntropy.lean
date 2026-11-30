-- Prove2me | Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
-- name    : SumDifference_FinEntropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:06:41.101977+00:00
-- url     : https://prove2.me/theorems/e47c42be-5a7b-42e2-b69b-dbdae73e02f1
-- title:
--   Fin Entropy
-- statement:
--   Definitions and structural lemmas for Fin Entropy, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Real
namespace SumsDifferences
variable {ι α : Type*}
noncomputable def entropy (s : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Real.negMulLog (p i)
noncomputable def pushWeight [DecidableEq α] (s : Finset ι) (p : ι → ℝ) (f : ι → α) (a : α) : ℝ :=
  ∑ i ∈ s with f i = a, p i
noncomputable def pushEntropy [DecidableEq α] (s : Finset ι) (p : ι → ℝ) (f : ι → α) : ℝ :=
  entropy (s.image f) (pushWeight s p f)
end SumsDifferences


