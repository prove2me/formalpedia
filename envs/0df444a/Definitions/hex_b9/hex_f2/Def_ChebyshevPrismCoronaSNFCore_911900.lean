-- Prove2me | Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900
-- name    : ChebyshevPrismCoronaSNFCore_911900
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T22:18:34.354917+00:00
-- url     : https://prove2.me/theorems/b9f2b69d-461f-514f-9cfc-292f4584796f
-- title:
--   Core Lean 4 Definitions for Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Lap
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices** (`ARR-2026-7RBKBDCJQF911900`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ChebyshevPrismCoronaSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-7RBKBDCJQF911900`](https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean (definitions)

/-!
F128 Lean 4.36.0 Constructive Core Kernel (Mathlib-free).
Proves 16 exact scalar arithmetic, dimension bookkeeping, Chebyshev recurrence,
and block-reduction rank/determinant identities matching the unimodular F128
reductions over Z. Honest boundary: formalizes the 16 scalar/dimension/recurrence
identities rather than general Z-module Smith normal form classification.
-/

namespace F128ChebyshevPrismCoronaCore

/-- Monic Chebyshev polynomial of the second kind evaluated at integer x. -/
def chebS (x : Int) : Nat -> Int
  | 0 => 1
  | 1 => x
  | k + 2 => x * chebS x (k + 1) - chebS x k

-- 1. Path prism ambient order matches unit block + reduced core.

-- 2. Cycle prism ambient order matches unit block + 2n core for r >= 2.

-- 3. Empty corona adjacency order decomposition: 2n + n*(m-1) = n*(m+1).

-- 4. Empty corona L/Q order decomposition: m*n + n = n*(m+1).

-- 5. Complete corona L/Q order decomposition for m >= 2: n + n*(m-2) + 2n = n*(m+1).

-- Auxiliary two-step claim for chebS 2.

-- 6. Scalar Chebyshev S_k at x = 2 equals k + 1.

-- Auxiliary two-step claim for chebS (-2).

-- 7. Scalar Chebyshev S_k at x = -2 equals (-1)^k * (k + 1).

-- 8. Exact pivot cancellation in complete corona L(G o K_m):
-- m*(m*lam + m^2 - 1) - (m^2 - 1)*(lam + m) = lam.

-- 9. Exact scalar determinant of complete corona L core at Laplacian eigenvalue lam.

-- 10. Exact pivot cancellation in complete corona Q(G o K_m).

-- 11. Exact scalar determinant of complete corona Q core at signless eigenvalue q.

-- 12. Even-length path prism L(K1 box P2) scalar check.

-- 13. Cycle prism 2x2 core determinant for s=1, D=3, r=3 equals -20.

-- 14. Cycle prism 2x2 core determinant for s=-1, D=3, r=4 equals 45.

-- 15. Empty corona edge count identity.

-- 16. Grid prism edge count identity.

end F128ChebyshevPrismCoronaCore


