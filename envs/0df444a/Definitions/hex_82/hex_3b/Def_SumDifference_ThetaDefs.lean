-- Prove2me | Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
-- name    : SumDifference_ThetaDefs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:08:36.606752+00:00
-- url     : https://prove2.me/theorems/823bc2ab-a23a-5b0e-b160-b4d5f9c70e70
-- title:
--   Theta Defs
-- statement:
--   Definitions and structural lemmas for Theta Defs, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaDefs.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Pointwise
namespace SumsDifferences
def Admissible (θ : ℝ) : Prop :=
  1 < θ ∧ ∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ A B : Finset ℤ,
    n₀ ≤ #A ∧ B.Nonempty ∧ (#(A + B) : ℝ) ≤ K * #A ∧
      c * (#(A + B) : ℝ) ^ θ ≤ (#(A - B) : ℝ)
noncomputable def theta : ℝ := sSup {t : ℝ | Admissible t}
end SumsDifferences


