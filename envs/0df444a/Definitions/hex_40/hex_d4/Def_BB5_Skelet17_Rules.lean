-- Prove2me | Definitions.hex_40.hex_d4.Def_BB5_Skelet17_Rules
-- name    : BB5_Skelet17_Rules
-- status  : Definition
-- author  : @ichxorya
-- created : 2026-12-09T16:45:06.891978+00:00
-- url     : https://prove2.me/theorems/40d474e7-c9e2-5189-a238-05241e68a853
-- title:
--   Abstract rewriting rules of Skelet #17 (Increment / Zero / Overflow / TryHalve)
-- statement:
--   The abstract rewriting system that governs the sporadic machine Skelet #17, following Chris Xu's analysis and its Coq formalization in Coq-BB5 (`BB5_Skelet17.v`).
--
--   A **state** is a pair $(x, [a_0, a_1, \dots, a_{k-1}])$ of a natural number and a finite list of naturals. A state $(x+1, xs)$ encodes the tape configuration $\mathrm{lower}(x :: xs)$ of Skelet #17: blocks $(10)^{a_i}$ separated by single $1$s, with the head on the right in state $C$. Below, "$xs$ is admissible" means that every entry of $xs$ is nonzero and even.
--
--   - **Increment.** If $x$ is even, $xs$ is admissible and $y$ is odd, then $(x+1,\ xs \mathbin{+\!\!+} y{:}z{:}zs) \to (x,\ xs \mathbin{+\!\!+} y{:}(z+1){:}zs)$. If $x$ is odd, then $(x+1,\ y{:}xs) \to (x,\ (y+1){:}xs)$.
--   - **Zero.** If $xs$ is admissible and $x$ and $y$ are even, then $(x+1,\ xs \mathbin{+\!\!+} [y]) \to (x,\ xs \mathbin{+\!\!+} [y+1, 0, 0])$.
--   - **Overflow.** If $xs$ is admissible, $x$ is even and $y$ is odd, then $(x+1,\ xs \mathbin{+\!\!+} [y]) \to (x+1,\ xs \mathbin{+\!\!+} [y+1, 0])$.
--   - **TryHalve.** $(0,\ a{:}as) \to (a+1,\ as)$, and $(x+1, xs)$ is left unchanged.
--
--   A macro step `Step` is an Increment, a Zero, or an Overflow followed by a Zero, in each case followed by TryHalve.
-- source:
--   Coq-BB5, CoqBB5/BB5/BB5_Skelet17.v (inductives Increment, Halve, Zero, Overflow, TryHalve), https://github.com/ccz181078/Coq-BB5; bbchallenge Collaboration, arXiv:2509.12337, Section 5 (Skelet #17)

import Mathlib

/-!
# The abstract rewriting system behind Skelet #17

Following Chris Xu's analysis of Skelet #17 and its Coq formalization in Coq-BB5
(`CoqBB5/BB5/BB5_Skelet17.v`, inductives `Increment`, `Halve`, `Zero`, `Overflow`,
`TryHalve`). A state is a pair `(x, xs)` of a natural number and a list of naturals;
`(x + 1, xs)` encodes the tape `lower (x :: xs)` of the Skelet #17 machine.
-/

namespace BB5.Skelet17Rules

/-- A state of the abstract system. -/
abbrev State := ℕ × List ℕ

/-- Increment rule (two cases). -/
inductive Increment : State → State → Prop
  | even (x : ℕ) (xs : List ℕ) (y z : ℕ) (zs : List ℕ) :
      Even x → (∀ a ∈ xs, a ≠ 0) → (∀ a ∈ xs, Even a) → Odd y →
      Increment (x + 1, xs ++ y :: z :: zs) (x, xs ++ y :: (z + 1) :: zs)
  | odd (x y : ℕ) (xs : List ℕ) :
      Odd x → Increment (x + 1, y :: xs) (x, (y + 1) :: xs)

/-- Zero rule: the last entry is even. -/
inductive Zero : State → State → Prop
  | intro (x : ℕ) (xs : List ℕ) (y : ℕ) :
      (∀ a ∈ xs, a ≠ 0) → (∀ a ∈ xs, Even a) → Even x → Even y →
      Zero (x + 1, xs ++ [y]) (x, xs ++ [y + 1, 0, 0])

/-- Overflow rule: the last entry is odd. -/
inductive Overflow : State → State → Prop
  | intro (x : ℕ) (xs : List ℕ) (y : ℕ) :
      (∀ a ∈ xs, a ≠ 0) → (∀ a ∈ xs, Even a) → Even x → Odd y →
      Overflow (x + 1, xs ++ [y]) (x + 1, xs ++ [y + 1, 0])

/-- Halve when the counter is `0`, otherwise do nothing. -/
inductive TryHalve : State → State → Prop
  | halve (x : ℕ) (xs : List ℕ) : TryHalve (0, x :: xs) (x + 1, xs)
  | keep (x : ℕ) (xs : List ℕ) : TryHalve (x + 1, xs) (x + 1, xs)

/-- One macro step: `Increment` or `Zero` or `Overflow` followed by `Zero`, then `TryHalve`. -/
def Step (s t : State) : Prop :=
  (∃ u, Increment s u ∧ TryHalve u t) ∨
  (∃ u, Zero s u ∧ TryHalve u t) ∨
  (∃ u v, Overflow s u ∧ Zero u v ∧ TryHalve v t)

end BB5.Skelet17Rules


