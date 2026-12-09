-- Prove2me | Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN
-- name    : GeneralizedPetersenSNFCore_9CGTVN
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T13:58:43.427168+00:00
-- url     : https://prove2.me/theorems/b55bee9e-5641-5516-bd82-9270c0e4fca3
-- title:
--   Core Lean 4 Definitions for Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resona
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GeneralizedPetersenSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-2FW172CKZV9CGTVN`](https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean (definitions)

-- SPDX-License-Identifier: MIT
-- GeneralizedPetersenSNFCore.lean: 16 scalar & polynomial core lemmas for F158 (GP(n,2) & GP(n,3))

namespace GeneralizedPetersenSNFCore

def nullityGP2A (n : Nat) : Nat :=
  (if n % 3 = 0 then 2 else 0) + (if n % 10 = 0 then 4 else 0)

def gp2RankA (n : Nat) : Nat := 2 * n - nullityGP2A n

def gp3BipartiteF2Bound (n : Nat) : Nat := 2 * n - 2

end GeneralizedPetersenSNFCore


