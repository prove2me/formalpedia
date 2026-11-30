-- Prove2me | Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
-- name    : SumDifference_EntropySumsetCalculus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:41:09.220695+00:00
-- url     : https://prove2.me/theorems/ae8cefb9-4271-4300-ba0b-694b58a41543
-- title:
--   Entropy Sumset Calculus
-- statement:
--   Definitions and structural lemmas for Entropy Sumset Calculus, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Real Pointwise
namespace SumsDifferences
namespace CoupledEntropy
section general
variable {ι ι' α : Type*}
end general
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def IsLaw (f : AddMonoidAlgebra ℝ G) : Prop :=
  (∀ x, 0 ≤ f.coeff x) ∧ ∑ x ∈ f.coeff.support, f.coeff x = 1
noncomputable def ent (f : AddMonoidAlgebra ℝ G) : ℝ :=
  entropy f.coeff.support (⇑f.coeff)
noncomputable def margFst (Γ : Finset (G × G)) : AddMonoidAlgebra ℝ G :=
  ∑ q ∈ Γ, AddMonoidAlgebra.single q.1 ((#Γ : ℝ)⁻¹)
noncomputable def margSnd (Γ : Finset (G × G)) : AddMonoidAlgebra ℝ G :=
  ∑ q ∈ Γ, AddMonoidAlgebra.single q.2 ((#Γ : ℝ)⁻¹)
end CoupledEntropy
end SumsDifferences


