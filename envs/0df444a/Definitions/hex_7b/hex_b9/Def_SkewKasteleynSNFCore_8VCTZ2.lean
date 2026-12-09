-- Prove2me | Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2
-- name    : SkewKasteleynSNFCore_8VCTZ2
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T14:05:28.291381+00:00
-- url     : https://prove2.me/theorems/7bb97d5b-e331-596e-8dda-e2990afbd28e
-- title:
--   Core Lean 4 Definitions for Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibon
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SkewKasteleynSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-5RGTY9X0V18VCTZ2`](https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean (definitions)

/-
  SkewKasteleynSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F101:
  "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module
   Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the
   Rotational vs. Doubly-Regular Tournament Dichotomy"
  (ARR-2026-5RGTY9X0V18VCTZ2).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace SkewKasteleynCore

/-- 3. Kasteleyn 3 x 2m strip dimer sequence a_0 = 1, a_1 = 3, a_{m+2} = 4*a_{m+1} - a_m:
    strictly increasing and always odd. -/
def strip3 : Nat → Nat
  | 0 => 1
  | 1 => 3
  | m + 2 => 4 * strip3 (m + 1) - strip3 m

/-- 4. Fibonacci sequence and Kasteleyn Prism C_n [] K_2 divisibility and multiplicity sums. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

end SkewKasteleynCore


