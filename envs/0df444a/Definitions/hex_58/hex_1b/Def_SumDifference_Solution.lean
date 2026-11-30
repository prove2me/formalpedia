-- Prove2me | Definitions.hex_58.hex_1b.Def_SumDifference_Solution
-- name    : SumDifference_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:46:32.06284+00:00
-- url     : https://prove2.me/theorems/581b46f8-9360-4122-b3ca-afa5c1a9b1e0
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Pointwise
namespace SumDifferenceResults
def Admissible (t : ℝ) : Prop :=
  1 < t ∧ ∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ A B : Finset ℤ,
    n₀ ≤ #A ∧ B.Nonempty ∧ (#(A + B) : ℝ) ≤ K * #A ∧
      c * (#(A + B) : ℝ) ^ t ≤ (#(A - B) : ℝ)
noncomputable def theta : ℝ := sSup {t : ℝ | Admissible t}
def pairCeilingExponents : Set ℝ :=
  {lam : ℝ | ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam}
noncomputable def pairExponent : ℝ := sInf pairCeilingExponents
end SumDifferenceResults


