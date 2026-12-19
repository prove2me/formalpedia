-- Prove2me | Definitions.hex_c8.hex_c5.Def_P11_FourMomentsModel
-- name    : P11_FourMomentsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:49:14.140483+00:00
-- url     : https://prove2.me/theorems/c8c5f223-3d0f-5550-b9e6-dcb0a2e69d60
-- title:
--   Integer-valued samples avoiding the open interval (4,8)
-- statement:
--   The first and second raw moments are expressed using sums and the cardinality of a finite index set. The four-value case permits only 0, 4, 8 and 12. The more general bound requires only that each integer value be at most 4 or at least 8.
-- source:
--   Historical P13 workbench B/p11-mod-four-moments/Code.lean, P13B.ModFourMoments.momentObstruction (SHA-256 d656bd386eff11520a60020a9f0fad8d15a5e610271c6e7c0540afead27aee88). Scope from PROOF-SCOPE.md. The general gap inequality and its equality witness extend the original obstruction.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators

namespace P11FourMoments

def fourValues (z : ℤ) : Prop := z = 0 ∨ z = 4 ∨ z = 8 ∨ z = 12

structure Statement : Prop where
  lower : ∀ {X : Type} [Fintype X] (c : X → ℤ), (∀ x, c x ≤ 4 ∨ 8 ≤ c x) →
    12 * (∑ x, c x) - 32 * (Fintype.card X : ℤ) ≤ ∑ x, (c x)^2
  meanSix : ∀ {X : Type} [Fintype X] (c : X → ℤ), (∀ x, c x ≤ 4 ∨ 8 ≤ c x) →
    (∑ x, c x) = 6 * (Fintype.card X : ℤ) →
    40 * (Fintype.card X : ℤ) ≤ ∑ x, (c x)^2
  obstruction : ∀ {X : Type} [Fintype X] [Nonempty X] (c : X → ℤ),
    (∀ x, fourValues (c x)) → (∑ x, c x) = 6 * (Fintype.card X : ℤ) →
    (∑ x, (c x)^2) = 39 * (Fintype.card X : ℤ) → False
  attained : ∃ c : Bool → ℤ, (∀ x, fourValues (c x)) ∧
    (∑ x, c x) = 6 * (Fintype.card Bool : ℤ) ∧
    (∑ x, (c x)^2) = 40 * (Fintype.card Bool : ℤ)

end P11FourMoments


