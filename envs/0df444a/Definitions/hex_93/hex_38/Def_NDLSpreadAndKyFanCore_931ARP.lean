-- Prove2me | Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
-- name    : NDLSpreadAndKyFanCore_931ARP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T14:13:11.832739+00:00
-- url     : https://prove2.me/theorems/93387ded-e3cc-5721-9552-4dba17f97de3
-- title:
--   Core Lean 4 Definitions for Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws f
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian** (`ARR-2026-3WRZAWK3GB931ARP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/NDLSpreadAndKyFanCore.lean` ([AIRR.SCIENCE record `ARR-2026-3WRZAWK3GB931ARP`](https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean (definitions)

/-
  Frontier F49 (ARR-2026-3WRZAWK3GB931ARP):
  Constructive Lean 4.36.0 Core for Exact Universal Spectral Spread 1/2
  of Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws
  for the Normalized Distance Laplacian.

  Standalone, Mathlib-free, strictly constructive:
    - 0 Classical.choice
    - 0 sorryAx
    - 0 Lean.ofReduceBool
    - Compiles cleanly under `lean -DwarningAsError=true`.
-/

namespace NDLSpread

/-! ### 1. Exact Sum-of-Squares Helpers over `Int` -/

/-! ### 2. Theorem 1.1: Exact Rational Spectrum of `G_{3m+1} = I_{m+1} v (K_m U K_m)` & `G_{3m}` -/

/-! ### 3. Theorem 1.3: Spectral Concentration Circle, Global Graph Spread `(1 + 2*sqrt(2))/3`, and Ky Fan Bounds -/

/--
Theorem 9 (Ky Fan `k`-Sum Cauchy-Schwarz Core over Lists):
For any integer list `xs`, `(sumInt xs)^2 <= xs.length * sumSqInt xs`.
-/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqInt xs

def pairDiffSqRow (a : Int) : List Int → Int
  | [] => 0
  | y :: ys => (a - y) * (a - y) + pairDiffSqRow a ys

def pairDiffSq : List Int → List Int → Int
  | [], _ => 0
  | x :: xs, ys => pairDiffSqRow x ys + pairDiffSq xs ys

/-! ### 4. Zero-Axiom Kernel `decide` Certificates -/

/-! ### 5. Exhaustive Axiom Audit -/

end NDLSpread


