-- Prove2me | Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
-- name    : SumDifference_ThetaTwoCopyLemma
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:06:37.961813+00:00
-- url     : https://prove2.me/theorems/ba620aed-f63a-445d-9f0d-1cc6918ad1ac
-- title:
--   Theta Two Copy Lemma
-- statement:
--   Definitions and structural lemmas for Theta Two Copy Lemma, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaTwoCopyLemma.lean

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
public import Definitions.hex_35.hex_37.Def_SumDifference_LinearFormsPairs
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Real Pointwise
namespace SumsDifferences
namespace CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end CoupledForms
end SumsDifferences


