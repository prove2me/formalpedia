-- Prove2me | Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
-- name    : SumDifference_EntropyEquality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:02:37.865983+00:00
-- url     : https://prove2.me/theorems/1079f4f9-41c2-5e95-a361-5b45e036d8b0
-- title:
--   Entropy Equality
-- statement:
--   Definitions and structural lemmas for Entropy Equality, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Real
namespace SumsDifferences
variable {ι α β γ : Type*}
section Pair
variable [DecidableEq α] [DecidableEq β]
end Pair
section DataProcessing
variable [DecidableEq α] [DecidableEq γ]
end DataProcessing
end SumsDifferences


