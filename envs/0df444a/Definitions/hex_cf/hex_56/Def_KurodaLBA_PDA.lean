-- Prove2me | Definitions.hex_cf.hex_56.Def_KurodaLBA_PDA
-- name    : KurodaLBA_PDA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:48.671231+00:00
-- url     : https://prove2.me/theorems/cf565385-5c49-5825-a6be-caf18e34fa69
-- title:
--   Nondeterministic pushdown storage automata
-- statement:
--   A **nondeterministic pushdown automaton** over the input alphabet $V_1$ has finite sets of states and stack symbols, an initial state, an initial stack symbol, a set of final states and a transition relation giving, for a state, an input letter or no input ($\varepsilon$-move) and the top stack symbol, finitely many pairs (new state, string replacing the top symbol). A move pops the top symbol, reads one letter (or none) and pushes the string. The language accepted is the set of inputs $w$ such that some sequence of moves from the initial state with the initial stack symbol reads all of $w$ and ends in a final state.
--
--   **Formalization Note** The paper does not define pushdown storage automata (it cites Chomsky 1962 and Schützenberger 1963); this is the standard one-way nondeterministic model with acceptance by final state (acceptance by empty stack gives the same class of languages).
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary 2 (to Theorem 3), p. 222 (cites Chomsky 1962)

import Mathlib

/-!
Nondeterministic pushdown storage automata, needed for Corollary 2 (to Theorem 3) of Kuroda,
Inform. Control 7 (1964), p. 222.  The paper does not define them (it cites Chomsky 1962); this
is the standard one-way nondeterministic pushdown automaton with `ε`-moves, accepting by final
state.
-/

namespace KurodaLBA

/-- A nondeterministic pushdown automaton over the input alphabet `α`: finite states `Q`, finite
stack alphabet `Z`, initial state `q₀`, initial stack symbol `z₀`, final states, and a transition
relation `δ q a z` (`a = none` an `ε`-move) giving finitely many pairs `(q', β)`: enter `q'` and
replace the top stack symbol `z` by the string `β` (leftmost symbol on top). -/
structure PDA (α : Type) where
  /-- states -/
  Q : Type
  /-- the state set is finite -/
  [instFintypeQ : Fintype Q]
  /-- stack alphabet -/
  Z : Type
  /-- the stack alphabet is finite -/
  [instFintypeZ : Fintype Z]
  /-- initial state -/
  q₀ : Q
  /-- initial stack symbol -/
  z₀ : Z
  /-- final states -/
  final : Set Q
  /-- transition relation -/
  δ : Q → Option α → Z → Set (Q × List Z)
  /-- finitely many moves for each triple -/
  δ_finite : ∀ q a z, (δ q a z).Finite

attribute [instance] PDA.instFintypeQ PDA.instFintypeZ

variable {α : Type}

/-- An instantaneous description: state, unread input, stack (top first). -/
structure PDA.Cfg (P : PDA α) where
  /-- current state -/
  state : P.Q
  /-- unread input -/
  input : List α
  /-- stack contents, top first -/
  stack : List P.Z

/-- One move: pop the top stack symbol `z`, read one input letter or none, push `β`. -/
def PDA.Step (P : PDA α) (c c' : P.Cfg) : Prop :=
  ∃ z γ, c.stack = z :: γ ∧
    ((∃ q' β, (q', β) ∈ P.δ c.state none z ∧ c' = ⟨q', c.input, β ++ γ⟩) ∨
      ∃ a w q' β, c.input = a :: w ∧ (q', β) ∈ P.δ c.state (some a) z ∧ c' = ⟨q', w, β ++ γ⟩)

/-- The language accepted by `P` (by final state): the inputs `w` from which some sequence of
moves, starting in `q₀` with stack `z₀`, reads all of `w` and reaches a final state. -/
def PDA.language (P : PDA α) : Language α :=
  {w | ∃ q ∈ P.final, ∃ γ : List P.Z,
    Relation.ReflTransGen P.Step ⟨P.q₀, w, [P.z₀]⟩ ⟨q, [], γ⟩}

end KurodaLBA


