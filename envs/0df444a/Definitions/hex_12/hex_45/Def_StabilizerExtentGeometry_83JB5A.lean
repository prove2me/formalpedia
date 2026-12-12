-- Prove2me | Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
-- name    : StabilizerExtentGeometry_83JB5A
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T00:58:01.194735+00:00
-- url     : https://prove2.me/theorems/12457d27-9120-5fda-9dc1-a70829474126
-- title:
--   Core Lean 4 Definitions for Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Complete Qudit Strange-Norrell Dichotomy** (`ARR-2026-1QCYDHC8HD83JB5A`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/StabilizerExtentGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-1QCYDHC8HD83JB5A`](https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean (definitions)

/-
StabilizerExtentGeometry.lean
Standalone zero-Mathlib Lean 4.36.0 formalization of exact algebraic,
combinatorial, and inductive foundations for:
  "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams,
   Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and
   the Complete Qudit Strange-Norrell Dichotomy"

Every theorem is proved from first principles using Lean 4 core only (0 sorry,
0 external imports, -DwarningAsError=true).
-/

namespace StabilizerExtentGeometry

/-! ## Section 1: Exact Integer-Power Dual Feasibility & Phase-Diagram Foundations (Theorem 2.1) -/

/-! ## Section 2: Rank-Nullity Affine-Fiber Multiplicativity Step (Theorem 3.1) -/

/-! ## Section 3: Dicke State |D_n^2> Fidelity Maximization & Quadratic-Phase Parity (Theorem 4.1) -/

def edgeEval (s : Fin 6 → Bool) (Q : Fin 6 → Fin 6 → Bool) (j k : Fin 6) : Bool :=
  xor (xor (s j) (s k)) (Q j k)

def all15Pairs : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,2),(1,3),(1,4),(1,5),
   (2,3),(2,4),(2,5),
   (3,4),(3,5),
   (4,5)]

def allOnesEval (s : Fin 6 → Bool) (Q : Fin 6 → Fin 6 → Bool) : Bool :=
  let lin := xor (s 0) (xor (s 1) (xor (s 2) (xor (s 3) (xor (s 4) (s 5)))))
  let quad := all15Pairs.foldl (fun acc p => xor acc (Q p.1 p.2)) false
  xor lin quad

def sixteenFoldParity (s : Fin 6 → Bool) (Q : Fin 6 → Fin 6 → Bool) : Bool :=
  let edgePar := all15Pairs.foldl (fun acc p => xor acc (edgeEval s Q p.1 p.2)) false
  xor edgePar (allOnesEval s Q)

def signedSum (xs : List Bool) : Int :=
  xs.foldl (fun acc b => acc + if b then (-1 : Int) else 1) 0

def xorList (xs : List Bool) : Bool :=
  xs.foldl xor false

/-! ## Section 4: Exact All-n Affine Wigner-Poisson Induction for Strange State |S_3>^{\otimes n} (Theorem 5.1) -/

/-- Cleared-denominator integer form G(n, k) := 6^n * g(n, k) for Theorem 5.1:
      g(n, 2m)   = 3^{-(n - m)}       => G(n, 2m)   = 2^n * 3^m
      g(n, 2m+1) = (1/2) 3^{-(n-m-1)} => G(n, 2m+1) = 2^(n-1) * 3^(m+1).
    At k = n (Lagrangian subspaces), g(n, n) = 3^{-floor(n/2)} * 2^{-(n mod 2)}. -/
def G_strange (n k : Nat) : Nat :=
  if k % 2 = 0 then
    2 ^ n * 3 ^ (k / 2)
  else
    2 ^ (n - 1) * 3 ^ (k / 2 + 1)

/-! ## Section 5: Norrell Multiplicativity, Odd-Prime d >= 5 Collapse & Mana-Extent Separation (Theorem 6.1) -/

end StabilizerExtentGeometry


