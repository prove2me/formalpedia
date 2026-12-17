-- Prove2me | Definitions.hex_e0.hex_0c.Def_Sublemma_Rem_mo_154600
-- name    : Sublemma_Rem_mo_154600
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:41.737619+00:00
-- url     : https://prove2.me/theorems/e00c7e01-c2fc-57d8-bf0f-27606aa31383
-- title:
--   Helpers for mo:154600
-- statement:
--   Lean definitions for Separating infinite words sharing factors by automata.
--
--   Source: https://mathoverflow.net/questions/154600
-- source:
--   https://mathoverflow.net/questions/154600

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A nondeterministic Büchi automaton over the alphabet `X` with the `s` states `Fin s`. -/
structure BuchiAutomaton (X : Type) (s : ℕ) where
  init : Set (Fin s)
  trans : Fin s → X → Set (Fin s)
  acc : Set (Fin s)

/-- `ρ` is a run of `A` on the infinite word `ξ`. -/
def IsRun {X : Type} {s : ℕ} (A : BuchiAutomaton X s) (ξ : ℕ → X) (ρ : ℕ → Fin s) : Prop :=
  ρ 0 ∈ A.init ∧ ∀ n, ρ (n + 1) ∈ A.trans (ρ n) (ξ n)

/-- Büchi acceptance: some run visits an accepting state infinitely often. -/
def Accepts {X : Type} {s : ℕ} (A : BuchiAutomaton X s) (ξ : ℕ → X) : Prop :=
  ∃ ρ : ℕ → Fin s, IsRun A ξ ρ ∧ ∀ N : ℕ, ∃ n, N ≤ n ∧ ρ n ∈ A.acc

/-- `A` accepts one of the two words but not the other. -/
def Separates {X : Type} {s : ℕ} (A : BuchiAutomaton X s) (ξ η : ℕ → X) : Prop :=
  (Accepts A ξ ∧ ¬ Accepts A η) ∨ (Accepts A η ∧ ¬ Accepts A ξ)

/-- `F_k^∞(ξ)`: the factors of length `k` of `ξ` that occur infinitely often. -/
def InfFactors {X : Type} (k : ℕ) (ξ : ℕ → X) : Set (Fin k → X) :=
  {w | ∀ N : ℕ, ∃ p, N ≤ p ∧ ∀ j : Fin k, ξ (p + j) = w j}

/-- `ξ ∼_k^∞ η`: same prefix of length `k` and same factors of length `k` occurring infinitely
often. -/
def SimInf {X : Type} (k : ℕ) (ξ η : ℕ → X) : Prop :=
  (∀ j, j < k → ξ j = η j) ∧ InfFactors k ξ = InfFactors k η

end Problem


