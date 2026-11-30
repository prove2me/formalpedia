-- Prove2me | Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
-- name    : SumDifference_CopyLemma
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:22:42.349404+00:00
-- url     : https://prove2.me/theorems/651874da-c19c-5a18-9b3b-8dca943968cb
-- title:
--   Copy Lemma
-- statement:
--   Definitions and structural lemmas for Copy Lemma, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace SumsDifferences
namespace NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
def copySet (s : Finset ι) (K : ι → κ) : Finset (ι × ι) :=
  (s ×ˢ s).filter (fun q => K q.1 = K q.2)
noncomputable def copyW (s : Finset ι) (p : ι → ℝ) (K : ι → κ) (q : ι × ι) : ℝ :=
  p q.1 * p q.2 / pushWeight s p K (K q.1)
end NonShannon
end SumsDifferences


