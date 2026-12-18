-- Prove2me | Definitions.hex_19.hex_76.Def_TuzaBelowEightThirds_Contacts
-- name    : TuzaBelowEightThirds_Contacts
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:30:35.968735+00:00
-- url     : https://prove2.me/theorems/19760f4f-d5c8-5c16-9d8c-fa0e8e285294
-- title:
--   Contact-Graph Gate Firing Rules, Scaled Costs, and Small Triangle-Free Covers
-- statement:
--   This module formalizes the finite Boolean cost model for central two-gate contacts among selected free pages sharing a greedy group center. The predicate `TuzaContacts.fires` takes a vertex degree $d \in \mathbb{N}$ in the contact graph together with three Boolean crossing indicators (`gate`, `first`, `second`): when $d \ge 3$ the rule fires unconditionally whenever `gate` crosses, whereas for $d \le 2$ it fires when `gate` crosses together with at least one of its $d$ active incident partner gates. Enumerating all $2^3 = 8$ equiprobable Boolean triples in `TuzaContacts.trials`, the function `TuzaContacts.weight` counts firing outcomes (eight times the firing probability), yielding exact scaled weights $0, 2, 3, 4$ for degrees $0, 1, 2, \ge 3$ respectively.
--
--   To analyze the central contact graph $G_c$ on at most four selected pages of a nonsingleton group, `TuzaContacts.Graph` encodes an arbitrary simple undirected graph on four vertices $\{a, b, c, d\}$ via six Boolean adjacency flags (`ab`, `ac`, `ad`, `bc`, `bd`, `cd`). Supporting predicates and functions specify triangle-freeness (`triangleFree`, forbidding all four 3-cycles), vertex covers (`covers`, requiring every present edge to contain a selected endpoint), vertex degree (`deg`), maximum degree among selected cover vertices (`maxSelectedDegree`), and total scaled cover weight (`cost`, summing `weight (deg ...)` over selected vertices).
--
--   The module also bundles two certified finite-enumeration bounds used directly in Proposition 3.5: `three_gate_cover` proves that every triangle-free contact graph on $3$ vertices (encoded with an isolated fourth vertex) admits a $1$-vertex cover of cost at most $3$, and `four_gate_cover` proves that every triangle-free contact graph on $4$ vertices admits a vertex cover of cost at most $6$ consisting either of a single vertex or of two vertices each having degree at most $2$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2 (Proposition 3.5) / Contacts.lean

import Std

namespace TuzaBelowEightThirds

namespace TuzaContacts

/-- For three neighbors it suffices to buy every crossing of the gate.
Otherwise a crossing neighbor is needed. Unused bits are ignored. -/
def fires (degree : Nat) (gate first second : Bool) : Bool :=
  gate && (decide (3 ≤ degree) ||
    (decide (1 ≤ degree) && first) || (decide (2 ≤ degree) && second))

def trials : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].map fun c => (a, b, c)

def weight (degree : Nat) : Nat :=
  trials.countP fun (g, x, y) => fires degree g x y


structure Graph where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def triangleFree (g : Graph) : Bool :=
  !(g.ab && g.ac && g.bc) && !(g.ab && g.ad && g.bd) &&
  !(g.ac && g.ad && g.cd) && !(g.bc && g.bd && g.cd)

def covers (g : Graph) (a b c d : Bool) : Bool :=
  (!g.ab || a || b) && (!g.ac || a || c) && (!g.ad || a || d) &&
  (!g.bc || b || c) && (!g.bd || b || d) && (!g.cd || c || d)

def deg (x y z : Bool) : Nat := x.toNat + y.toNat + z.toNat

def maxSelectedDegree (g : Graph) (a b c d : Bool) : Nat :=
  max (max (a.toNat * deg g.ab g.ac g.ad) (b.toNat * deg g.ab g.bc g.bd))
      (max (c.toNat * deg g.ac g.bc g.cd) (d.toNat * deg g.ad g.bd g.cd))

def cost (g : Graph) (a b c d : Bool) : Nat :=
  a.toNat * weight (deg g.ab g.ac g.ad) + b.toNat * weight (deg g.ab g.bc g.bd) +
  c.toNat * weight (deg g.ac g.bc g.cd) + d.toNat * weight (deg g.ad g.bd g.cd)

/-- Add an isolated fourth vertex for the three-gate case. -/
theorem three_gate_cover (ab ac bc : Bool)
    (h : triangleFree ⟨ab, ac, false, bc, false, false⟩ = true) :
    ∃ a b c : Bool, covers ⟨ab, ac, false, bc, false, false⟩ a b c false = true ∧
      cost ⟨ab, ac, false, bc, false, false⟩ a b c false ≤ 3 ∧
      a.toNat + b.toNat + c.toNat = 1 := by
  revert h
  cases ab <;> cases ac <;> cases bc <;> decide

set_option maxHeartbeats 2000000 in
theorem four_gate_cover (g : Graph) (h : triangleFree g = true) :
    ∃ a b c d : Bool, covers g a b c d = true ∧ cost g a b c d ≤ 6 ∧
      ((a.toNat + b.toNat + c.toNat + d.toNat = 1) ∨
       (a.toNat + b.toNat + c.toNat + d.toNat = 2 ∧ maxSelectedDegree g a b c d ≤ 2)) := by
  revert h
  cases g with
  | mk ab ac ad bc bd cd =>
    cases ab <;> cases ac <;> cases ad <;> cases bc <;> cases bd <;> cases cd <;> decide


end TuzaContacts

end TuzaBelowEightThirds


