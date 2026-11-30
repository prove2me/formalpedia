-- Prove2me | Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
-- name    : SumDifference_ThetaMultiScaleCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:03:05.609946+00:00
-- url     : https://prove2.me/theorems/8db3c0ff-cf04-4725-b358-05437fed28e5
-- title:
--   Theta Multi Scale Core
-- statement:
--   Definitions and structural lemmas for Theta Multi Scale Core, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Pointwise
namespace SumsDifferences
namespace MultiScale
section general
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
end general
end MultiScale
def pairCeilingExponents : Set ℝ :=
  {lam : ℝ | ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam}
noncomputable def lamSup : ℝ := sInf pairCeilingExponents
end SumsDifferences


