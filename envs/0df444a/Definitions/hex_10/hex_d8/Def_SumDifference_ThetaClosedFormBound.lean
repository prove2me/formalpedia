-- Prove2me | Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
-- name    : SumDifference_ThetaClosedFormBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:28:52.823856+00:00
-- url     : https://prove2.me/theorems/10d8f889-1c6a-5226-91c1-50539c5beb8d
-- title:
--   Theta Closed Form Bound
-- statement:
--   Definitions and structural lemmas for Theta Closed Form Bound, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Real Pointwise
namespace SumsDifferences
namespace CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def mirror (Γ : Finset (G × G)) : Finset (G × G) := Γ.image (fun q => (-q.2, -q.1))
noncomputable def negMap : AddMonoidAlgebra ℝ G →+* AddMonoidAlgebra ℝ G :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (negAddMonoidHom : G →+ G)
end CoupledForms
namespace ClosedForm
open CoupledEntropy CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
noncomputable def lamInf : ℝ := (37804 * exp 1 - 13144) / (21512 * exp 1 + 3148)
end ClosedForm
end SumsDifferences


