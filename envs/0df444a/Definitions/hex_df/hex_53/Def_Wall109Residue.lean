-- Prove2me | Definitions.hex_df.hex_53.Def_Wall109Residue
-- name    : Wall109Residue
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T21:11:33.626456+00:00
-- url     : https://prove2.me/theorems/df531353-586f-58a3-b114-e94a2c0aa2ce
-- title:
--   Havel–Hakimi traces and counterexamples to Written on the Wall II, Conjecture 109
-- statement:
--   A Havel–Hakimi trace starts with labelled nonnegative degrees. Remove a maximum entry $d>0$ and subtract one from each of the $d$ largest remaining entries, preserving nonnegativity. Ties may be broken arbitrarily. A trace ends when all entries are zero. Its residue $r$ is the number of entries left.
--
--   A counterexample of order $n$ consists of a connected simple graph on $n$ vertices, an independent set $I$, a Havel–Hakimi trace from its degrees, and a bound $B$ on the combined size of every two disjoint independent sets, satisfying
--   $$3|I|>r+2B.$$
--   The two sets are the colour classes of an induced bipartite graph. Taking a largest independent set and the sharp bound $B$ recovers the usual formulation.
-- source:
--   WOW109Minimum.lean, Wall109.small_order and Wall109.minimum109. Original question: E. DeLaVina, Written on the Wall II, Conjecture 109, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture109.lean . Known 13-vertex construction: https://github.com/chelokot/wowii-109-counterexample (Scope). This result concerns global minimality.

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Wall109
open Finset
variable {α : Type} [DecidableEq α]

/-- A legal Havel–Hakimi computation on labelled entries. The result is
the number of remaining zeros. Ties can be resolved in any order. -/
inductive HH : Finset α → (α → ℕ) → ℕ → Prop where
| done {V d} (zero : ∀ i ∈ V, d i = 0) : HH V d V.card
| step {V : Finset α} {d e : α → ℕ} {r : ℕ} {x : α} {D : Finset α}
    (hx : x ∈ V) (pos : 0 < d x) (mx : ∀ i ∈ V, d i ≤ d x)
    (sub : D ⊆ V.erase x) (size : D.card = d x)
    (top : ∀ i ∈ D, ∀ j ∈ V.erase x, j ∉ D → d j ≤ d i)
    (lower : ∀ i ∈ V.erase x, d i = e i + if i ∈ D then 1 else 0)
    (next : HH (V.erase x) e r) : HH V d r

end Wall109

namespace Wall109
open Finset
variable {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
def free (A : Finset α) := ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

open SimpleGraph
/-- A witness to the strict inequality needs only a lower bound for
independence and an upper bound for induced bipartite size. -/
def Bad (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (I : Finset (Fin n)) (r B : ℕ),
    G.Connected ∧ free G I ∧
    (∀ X Y : Finset (Fin n), Disjoint X Y → free G X → free G Y → X.card + Y.card ≤ B) ∧
    HH univ (fun i => G.degree i) r ∧ r + 2*B < 3*I.card

end Wall109


