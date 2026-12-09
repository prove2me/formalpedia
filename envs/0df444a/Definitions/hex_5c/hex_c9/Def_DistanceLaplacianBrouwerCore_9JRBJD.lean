-- Prove2me | Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD
-- name    : DistanceLaplacianBrouwerCore_9JRBJD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:59:14.940731+00:00
-- url     : https://prove2.me/theorems/5cc99268-d531-5611-99b4-7b46cbbc2e0a
-- title:
--   Core Lean 4 Definitions for Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture** (`ARR-2026-5VQH8XHREM9JRBJD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/DistanceLaplacianBrouwerCore.lean` ([AIRR.SCIENCE record `ARR-2026-5VQH8XHREM9JRBJD`](https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture", AIRR.SCIENCE record ARR-2026-5VQH8XHREM9JRBJD, https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/ (DOI: 10.5281/zenodo.24731163) â€” src/lean/DistanceLaplacianBrouwerCore.lean (definitions)

/-
  DistanceLaplacianBrouwerCore.lean
  Standalone, Mathlib-free constructive Lean 4.36.0 core for Frontier F43
  (ARR-2026-5VQH8XHREM9JRBJD):
    "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds
     for the Distance Laplacian Brouwer Conjecture"

  Strictly constructive:
    - 0 `Classical.choice`
    - 0 `sorryAx`
    - 0 `Lean.ofReduceBool`
    - Compiles cleanly under `lean -DwarningAsError=true`
-/

namespace DistanceLaplacianBrouwerCore

/-- Decidable check of Theorem 1.3(b)'s polynomial inequality at a given (D, n). -/
def checkDiamThreshold (D n : Nat) : Bool :=
  (List.range (3 * D - 3)).all fun i =>
    let r := i + 1
    3 * n * (n - 1) + r * (r + 1) * (r + 2) ≥ 6 * r * n + 3 * (D - 1) * r * (r + 1)

/-- Explicit list of (D, s) pairs for 2 <= D <= 31 where s = ceil((2/sqrt(3)) D^(3/2))
    (verified by 3*(s-1)^2 < 4*D^3 <= 3*s^2), certifying checkDiamThreshold D (s + 3*D) = true
    across the entire finite range below the D >= 31 analytic crossover! -/
def smallDiamTable : List (Nat × Nat) :=
  [(2, 4), (3, 6), (4, 10), (5, 13), (6, 17), (7, 22), (8, 27), (9, 32), (10, 37),
   (11, 43), (12, 48), (13, 55), (14, 61), (15, 68), (16, 74), (17, 81), (18, 89),
   (19, 96), (20, 104), (21, 112), (22, 120), (23, 128), (24, 136), (25, 145),
   (26, 154), (27, 162), (28, 172), (29, 181), (30, 190), (31, 200)]

end DistanceLaplacianBrouwerCore


