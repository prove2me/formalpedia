-- Prove2me | Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
-- name    : SumDifference_ProductLaw
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:22:58.798896+00:00
-- url     : https://prove2.me/theorems/0b1169fd-b4cc-483c-b4f8-7b0829c459e1
-- title:
--   Product Law
-- statement:
--   Definitions and structural lemmas for Product Law, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace SumsDifferences
variable {ι ν α β γ : Type*}
noncomputable def productLaw (p : ι → ℝ) (r : ν → ℝ) (z : ι × ν) : ℝ := p z.1 * r z.2
end SumsDifferences


