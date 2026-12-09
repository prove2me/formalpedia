-- Prove2me | Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ
-- name    : ParityPackingRigidityCore_9F19NQ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T21:26:52.283754+00:00
-- url     : https://prove2.me/theorems/e7b344c4-ca21-51e9-b7ee-a7448f882122
-- title:
--   Core Lean 4 Definitions for Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)** (`ARR-2026-0AYXQNJZVJ9F19NQ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ParityPackingRigidityCore.lean` ([AIRR.SCIENCE record `ARR-2026-0AYXQNJZVJ9F19NQ`](https://airr.science/papers/ARR-2026-0AYXQNJZVJ9F19NQ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)", AIRR.SCIENCE record ARR-2026-0AYXQNJZVJ9F19NQ, https://airr.science/papers/ARR-2026-0AYXQNJZVJ9F19NQ/ (DOI: 10.5281/zenodo.24731612) â€” src/lean/ParityPackingRigidityCore.lean (definitions)

/-
ParityPackingRigidityCore.lean
Standalone, Mathlib-free, strictly constructive Lean 4.36.0 formalization for Frontier F32
(ARR-2026-0AYXQNJZVJ9F19NQ):
"Parity-Induced Packing Rigidity and Exact Second-Order Separation for
Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)"

Scope:
  1. Parity-Induced Active Hypergraph Bounds (Section 2, ALL t >= 2, r = t mod 2):
     - odd-codegree handshaking bound: 2 * q_ge3 <= t * alpha,
     - universal active t-edge bound: 2 * E_act <= 3 * alpha (independent of r and t!),
     - elementary low/high-codegree (t + 1)-clique bound for t >= 3:
       6 * D^2 * k <= 3 * t * E * D^3 + t^2 * E^2 and t * E <= D^3 => 3 * k <= 2 * t * E * D.
  2. Sharp Even-r Constant for t = 2 (Theorem 1.1, resolving F31 Open Problem 1):
     - exact sum-of-squares quartic positivity:
       (a^2 + 28 a + 2968)^2 > 243 a^3 for ALL a : Nat,
     - sharp bound 3 * w <= alpha + 55 from 4 * k^2 <= 3 * alpha^3 and w*(w - 1) <= 2*k + 9*alpha,
     - uniform even-r packing rigidity: R(2K_2; r, 3, 2) <= P(r, 3, 2) + 19 for ALL even r >= 4
       (covering both r = 0, 2 mod 6 and r = 4 mod 6!).
  3. Pure-Integer General t >= 3 Parity Rigidity Elimination (Lemmas 4.1-4.2, Theorem 1.3):
     - constructive cubic AM-GM: X^3 <= A * B^2 => 3 * X <= A + 2 * B (via (A - B)^2(A + 8B) >= 0),
     - complete integer elimination yielding (t + 1) * w <= alpha + (t + 1) * (5 * t^2 * (t + 1)^2 + 14 * (t + 1))
       for ALL t >= 3 simultaneously, with zero real roots and zero Classical.choice.
  4. Zero-Axiom Concrete Decidable Certificates for Even-r Packings (r = 6, 8, 10):
     - explicit maximum triangle packings P(6,3,2)=4, P(8,3,2)=8, P(10,3,2)=13 yielding
       verified (2K_2; 2)-free 3-colorings of K_6, K_10, and K_15.

All public theorems are strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.
-/

namespace ParityPackingRigidityCore

/-! ## Section 1: Universal Parity-Induced Active Hypergraph Bounds (ALL t >= 2) -/

/-! ## Section 2: Sharp Even-r Parity Rigidity for t = 2 (Theorem 1.1) -/

/-! ## Section 3: Pure-Integer General t >= 3 Parity Rigidity Elimination (Lemmas 4.1-4.2, Theorem 1.3) -/

/-! ## Section 4: Zero-Axiom Concrete Even-r Maximum Packing Certificates (r = 6, 8, 10) -/

def is2K2Free (es : List (Nat × Nat)) : Bool :=
  es.all fun (u, v) => es.all fun (a, b) =>
    u == a || u == b || v == a || v == b

def verify3Coloring2Free (n r : Nat) (col : Nat → Nat → Nat × Nat × Nat) : Bool :=
  let verts := List.range n
  let edges := verts.flatMap fun u => (verts.filter (fun v => u < v)).map (fun v => (u, v))
  let validColors := edges.all fun (u, v) =>
    let (a, b, c) := col u v
    a < b && b < c && c < r
  let pairs := (List.range r).flatMap fun x =>
    ((List.range r).filter (fun y => x < y)).map (fun y => (x, y))
  let no2K2 := pairs.all fun (x, y) =>
    let gt := edges.filter fun (u, v) =>
      let (a, b, c) := col u v
      (x == a || x == b || x == c) && (y == a || y == b || y == c)
    is2K2Free gt
  validColors && no2K2

def packingColoring (triples : List (Nat × Nat × Nat)) (u v : Nat) : Nat × Nat × Nat :=
  let idx := min u v
  let last := triples.length - 1
  if idx < last then triples.getD idx (0, 1, 2) else triples.getD last (0, 1, 2)

/-- Maximum triangle packing of K_6: P(6, 3, 2) = 4 triples (leaving perfect matching {05, 14, 23}). -/
def pack6 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,3,4), (1,3,5), (2,4,5)]

/-- Maximum triangle packing of K_8: P(8, 3, 2) = 8 triples (leaving 4-matching {07, 16, 25, 34}). -/
def pack8 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,3,5), (0,4,6), (1,3,7), (1,4,5), (2,3,6), (2,4,7), (5,6,7)]

/-- Maximum triangle packing of K_10 (r = 4 mod 6): P(10, 3, 2) = 13 triples (leaving 6 edges). -/
def pack10 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,3,5), (0,4,7), (0,6,8), (1,3,6), (1,4,8), (1,5,7),
   (2,3,7), (2,4,6), (2,5,8), (3,8,9), (4,5,9), (6,7,9)]

end ParityPackingRigidityCore


