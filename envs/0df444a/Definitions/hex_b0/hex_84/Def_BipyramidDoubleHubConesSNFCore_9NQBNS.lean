-- Prove2me | Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS
-- name    : BipyramidDoubleHubConesSNFCore_9NQBNS
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T01:17:29.660201+00:00
-- url     : https://prove2.me/theorems/b084ee42-a892-5eb3-9714-12c124e41b34
-- title:
--   Core Lean 4 Definitions for Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BipyramidDoubleHubConesSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-58NV6BDY159NQBNS`](https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core arithmetic & Chebyshev-R/U lemmas for F157:
-- Bipyramids 2K_1 v C_n vs. Double-Hub Cycle Cones K_2 v C_n across (A, L, Q, D).

namespace BipyramidDoubleHubConesSNFCore

def chebR : Nat → Nat
  | 0 => 1
  | 1 => 5
  | k + 2 => 4 * chebR (k + 1) - chebR k

def chebU2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => 4 * chebU2 (m + 1) - chebU2 m

end BipyramidDoubleHubConesSNFCore


