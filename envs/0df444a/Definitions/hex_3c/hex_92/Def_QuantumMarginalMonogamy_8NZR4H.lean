-- Prove2me | Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
-- name    : QuantumMarginalMonogamy_8NZR4H
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:00:31.750168+00:00
-- url     : https://prove2.me/theorems/3c92f010-f876-5e83-a2b4-e86b1aff230e
-- title:
--   Core Lean 4 Definitions for Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry** (`ARR-2026-4NKM0KEQFD8NZR4H`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumMarginalMonogamy.lean` ([AIRR.SCIENCE record `ARR-2026-4NKM0KEQFD8NZR4H`](https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean (definitions)

/-
  QuantumMarginalMonogamy.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
  "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry"
  Author: Lluis Eriksson (2026), MIT License.
  All 26 theorems are verified with `-DwarningAsError=true`, zero `sorry`, and core axioms only.
-/

namespace QuantumMarginalMonogamy

/-! ### Section 2: 3-Qubit Monogamy–Polygamy Midpoint Duality & Exact Heron–Higuchi–Sudbery Ceiling -/

/-! ### Section 3: Nonlinear n-Qubit Polygon Deficit, Critical Exponent q* = 2, & Dicke Frontier -/

/-! ### Section 4: Unconditional Positive Shadow-Dual Purity Floors & AME Non-Existence Certificates -/

/-! ### Section 5: All-Dimension Tsallis-2 Triangle Inequalities, I-Concurrence Polygon, & (P_1, P_2) Envelope -/

/-- Theorem 5.1(b): Universal all-(n,d) I-concurrence-squared polygon inequality
    derived by structural list induction from pairwise Tsallis-2 subadditivity and pure-state symmetry. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-! ### Section 6: Universal Tripartite Tsallis-2 Polygamy, Purification Symmetry, & B|AC Witness -/

/-- Theorem 6.1(d): Universal nonnegativity of Tsallis-2 SSA across every finite convex mixture
    of B|AC-separable product terms (basis-independent entanglement witness). -/
def innerSepSum (pk : Int) (k : Nat) (overlapB asymAC : Nat → Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (pl, l) :: rest => pk * pl * overlapB k l * asymAC k l + innerSepSum pk k overlapB asymAC rest

def outerSepSum (all : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (pk, k) :: rest => innerSepSum pk k overlapB asymAC all + outerSepSum all overlapB asymAC rest

end QuantumMarginalMonogamy


