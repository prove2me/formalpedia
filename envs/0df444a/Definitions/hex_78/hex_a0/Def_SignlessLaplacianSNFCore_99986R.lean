-- Prove2me | Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R
-- name    : SignlessLaplacianSNFCore_99986R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:16:09.906031+00:00
-- url     : https://prove2.me/theorems/78a0c211-a04a-5334-b8c5-5a875eef3ad9
-- title:
--   Core Lean 4 Definitions for Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Unif
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SNF, and Chebyshev-Pell Prism and Mobius Ladder Classifications** (`ARR-2026-60W7YYZ3FY99986R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SignlessLaplacianSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-60W7YYZ3FY99986R`](https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean (definitions)

/-
  SignlessLaplacianSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F97:
  "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic
   Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci
   Wheel SNF, and Chebyshev-Pell Prism and Mobius Ladder Classifications"
  (ARR-2026-60W7YYZ3FY99986R).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace SignlessLaplacianCore

/-- 5. Fibonacci sequence and Wheel Q(W_{n+1}) divisibility chain:
    h_n = gcd(4*n, F_n) satisfies h_n | F_n | (4*n*F_n) / h_n, and
    h_n * ((4*n*F_n) / h_n) = 4*n*F_n. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fib (k + 1) + fib k

/-- 6. Chebyshev-Pell sequences u_k (odd prisms) and v_m (even Mobius ladders):
    u_0 = 1, u_1 = 3, u_{k+2} = 4*u_{k+1} - u_k;
    v_0 = 0, v_1 = 1, v_{m+2} = 4*v_{m+1} - v_m. -/
def chebU : Nat → Nat
  | 0 => 1
  | 1 => 3
  | k + 2 => 4 * chebU (k + 1) - chebU k

def chebV : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => 4 * chebV (m + 1) - chebV m

end SignlessLaplacianCore


