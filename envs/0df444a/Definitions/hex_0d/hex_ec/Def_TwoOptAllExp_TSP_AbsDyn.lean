-- Prove2me | Definitions.hex_0d.hex_ec.Def_TwoOptAllExp_TSP_AbsDyn
-- name    : TwoOptAllExp_TSP_AbsDyn
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:04.231403+00:00
-- url     : https://prove2.me/theorems/0decc46a-fa7a-5da5-8218-44d5255d7a0b
-- title:
--   Abstract improving steps between state assignments of $G_n$
-- statement:
--   State-level description of the 2-opt dynamics on the tours of the graph $G_n$ of §4 (Heimann–Hoang–Hougardy).
--
--   An *assignment of states* is a function $s$ from the state symbols $A_i, B_i, C_0, D_i, E_i$ to $\mathbb N$ (see `IsAssignment`). This file defines:
--
--   1. `exceptionPairs`: the pairs of values $\{0,3\}$ and $\{1,4\}$ of a state $E_i$ whose change is not realized by a 2-swap (Lemma 11).
--   2. `AStep n s s'`: an *abstract improving step* from $s$ to $s'$. It holds when $s'$ is a valid assignment (Lemma 11) obtained from $s$ by changing exactly one state $v$, the change is not one of the exceptional changes of $E_i$, and the change of $v$ from $s(v)$ to $s'(v)$ is listed in Table 5, the other states being those of $s$.
--   3. `LRealizes s s' l`: the change from $s$ to $s'$ is the one named by the label $l$, i.e. only the state of $l$ changes, and it changes in the way prescribed by $l$ ($D_i^j$: from $j-1$ to $j$ modulo $3$; $E_i^j$: from $j-1$ to $j$ modulo $5$).
--   4. `zeroS`: the all-zero assignment, the states of the initial tour $\tau_0$.
--
--   By Lemmas 11 and 12, an improving 2-swap between tours of $G_n$ is exactly an abstract improving step between their state assignments, so these definitions let one study the local search on $G_n$ purely combinatorially.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 submission #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.3 (Definition 10, Lemma 11, Table 5, pp. 16-19) and §4.4 (labels, p. 21)

import Mathlib
import Definitions.hex_6d.hex_ca.Def_TwoOptAllExp_TSP_Canonical

/-! Abstract (state-level) dynamics of 2-opt on the tours of `G_n` (Heimann–Hoang–Hougardy, §4.3–4.4). -/

namespace TwoOptAllExp.TSP

/-- The pairs `(r, r')` of values of `E_i` whose change is not a 2-swap (Lemma 11). -/
def exceptionPairs : List (ℕ × ℕ) := [(0, 3), (3, 0), (1, 4), (4, 1)]

/-- An improving single-state change at the level of state assignments: `s'` is a valid
assignment obtained from `s` by changing exactly one state `v`, the change is not one of the
exceptions of Lemma 11, and it is listed in Table 5. -/
def AStep (n : ℕ) (s s' : Var → ℕ) : Prop :=
  IsAssignment n s' ∧ ValidStates n s' ∧
    ∃ v, (∀ w, w ≠ v → s' w = s w) ∧ s v ≠ s' v ∧
      ¬ (∃ i, v = .E i ∧ (s v, s' v) ∈ exceptionPairs) ∧ Table5 n s v (s v) (s' v)

/-- The change from `s` to `s'` is the one labelled `l` (state-level version of `Realizes`). -/
def LRealizes (s s' : Var → ℕ) (l : Label) : Prop :=
  (∀ v, v ≠ l.var → s' v = s v) ∧ l.Changes (s l.var) (s' l.var)

/-- The all-zero assignment (the states of `τ₀`). -/
def zeroS : Var → ℕ := fun _ => 0

end TwoOptAllExp.TSP


