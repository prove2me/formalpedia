-- Prove2me | Definitions.hex_d0.hex_98.Def_QED_E172
-- name    : QED_E172
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:46:53.943608+00:00
-- url     : https://prove2.me/theorems/d0982e40-370e-58f4-9e46-e0bd26e73dbf
-- title:
--   QED-E172 statement definitions
-- statement:
--   Definitions for the QED problem QED-E172, ending with the proposition `Claim`.
--
--   Prove that there exists $N_0$ such that every integer $n\ge N_0$ can be written as $n=x_1^3+\cdots+x_6^3$ with $x_1,\dots,x_6\in\mathbb Z_{\ge0}$; equivalently $G(3)\le6$, where $G(3)$ is the least $s$ such that all sufficiently large integers are sums of $s$ non-negative cubes. (Known: $4\le G(3)\le7$.)
-- source:
--   QED open problem QED-E172, https://floration.github.io/QED/#QED-E172

import Mathlib
/-! QED-E172: Six cubes suffice for all large integers
Linnik proved in 1943 that every sufficiently large integer is a sum of at most seven cubes of
non-negative integers, and it is believed that four cubes suffice from some point on. Nobody has
proved even that six cubes suffice. Prove that every sufficiently large integer is a sum of six
cubes of non-negative integers.
Informal statement: There exists N₀ such that every integer n ≥ N₀ can be written as
n = x₁³ + ⋯ + x₆³ with x₁, …, x₆ ∈ ℤ_{≥0}; equivalently G(3) ≤ 6.
Formalization notes: Non-negative integers are `ℕ`; a representation is `x : Fin 6 → ℕ` with
`n = ∑ i, x i ^ 3`. Zero summands are allowed, so "at most six cubes" and "exactly six
non-negative cubes" coincide. Proving `Claim` = G(3) ≤ 6; `¬Claim` = infinitely many integers are
not sums of six non-negative cubes.
-/
namespace OpenProblems.QEDE172
noncomputable section

def Claim : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ x : Fin 6 → ℕ, n = ∑ i : Fin 6, x i ^ 3

end
end OpenProblems.QEDE172


