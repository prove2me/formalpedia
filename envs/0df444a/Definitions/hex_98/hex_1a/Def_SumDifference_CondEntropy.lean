-- Prove2me | Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
-- name    : SumDifference_CondEntropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:02:27.321253+00:00
-- url     : https://prove2.me/theorems/981a4c81-bdff-533b-acfc-3fcdcbbeb308
-- title:
--   Cond Entropy
-- statement:
--   Definitions and structural lemmas for Cond Entropy, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace SumsDifferences
variable {ι α β γ δ : Type*}
section Submodular
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
end Submodular
noncomputable def condEntropy [DecidableEq α] [DecidableEq β] (s : Finset ι) (p : ι → ℝ)
    (f : ι → α) (g : ι → β) : ℝ :=
  pushEntropy s p (fun i => (f i, g i)) - pushEntropy s p g
section Cond
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
end Cond
section Shearer
variable {ζ κ : Type*} [DecidableEq ζ] [DecidableEq κ]
end Shearer
end SumsDifferences


