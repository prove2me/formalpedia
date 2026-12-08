-- Prove2me | Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9
-- name    : SignedLaplacianSNFCore_9N3AT9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T08:14:59.427487+00:00
-- url     : https://prove2.me/theorems/91f5a16c-d486-53c1-8acd-194b52e0b0d6
-- title:
--   Core Lean 4 Definitions for Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SignedLaplacianSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-1J4TWXRBZN9N3AT9`](https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean (definitions)

/-
  SignedLaplacianSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F104:
  "Universal Integral Smith Normal Forms of Signed-Graph Laplacians:
   Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws,
   and Exact Antiperiodic Chebyshev Prism Classifications"
  (ARR-2026-1J4TWXRBZN9N3AT9).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace SignedLaplacianCore

/-- 12. Antiperiodic Chebyshev-Pell sequences c_k = T_k(2) and b_k (recurrence 4*x_{k+1} - x_k). -/
def chebC : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 => 4 * chebC (k + 1) - chebC k

def chebB : Nat → Nat
  | 0 => 1
  | 1 => 3
  | k + 2 => 4 * chebB (k + 1) - chebB k

end SignedLaplacianCore


