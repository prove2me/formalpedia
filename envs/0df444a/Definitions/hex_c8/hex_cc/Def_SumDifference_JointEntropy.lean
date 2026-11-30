-- Prove2me | Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
-- name    : SumDifference_JointEntropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:25:18.17781+00:00
-- url     : https://prove2.me/theorems/c8ccc693-8cbc-4128-912e-b3184ceb4eb6
-- title:
--   Joint Entropy
-- statement:
--   Definitions and structural lemmas for Joint Entropy, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
end SumsDifferences


