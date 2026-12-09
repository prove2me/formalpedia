-- Prove2me | Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP
-- name    : DistanceLaplacianSNFCore_9N6RBP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T01:54:31.803519+00:00
-- url     : https://prove2.me/theorems/ca6737f3-72b5-5a4e-b938-983fcb000ad3
-- title:
--   Core Lean 4 Definitions for Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/DistanceLaplacianSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-0CZQTD01EN9N6RBP`](https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean (definitions)

/-
  DistanceLaplacianSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F102:
  "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms:
   Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws,
   and Complete Hypercube Q_d Classifications"
  (ARR-2026-0CZQTD01EN9N6RBP).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace DistanceLaplacianCore

/-- 6. Chebyshev U_k(a/2) recurrence mod (a + 2): exact base cases for alternating sign pattern. -/
def chebU (a : Nat) : Nat → Int
  | 0 => 1
  | 1 => (a : Int)
  | k + 2 => (a : Int) * chebU a (k + 1) - chebU a k

end DistanceLaplacianCore


