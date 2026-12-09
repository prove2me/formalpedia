-- Prove2me | Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX
-- name    : JohnsonHalvedCubeSNFCore_88FBDX
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T11:24:06.853126+00:00
-- url     : https://prove2.me/theorems/0cb40130-12e5-5f1c-b0df-44cd5fe3043a
-- title:
--   Core Lean 4 Definitions for Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hyper
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/JohnsonHalvedCubeSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-6EMVT3CFN388FBDX`](https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core arithmetic, distance-rank, and SNF exponent identities for F148:
-- Johnson Graphs J(n,k), Halved Hypercubes (1/2)Q_d, and T(8) vs. Chang Graphs.

namespace JohnsonHalvedCubeSNFCore

def halfCubeOrder (d : Nat) : Nat := 2 ^ (d - 1)
def johnsonDeg (n k : Nat) : Nat := k * (n - k)
def triEdgeCount (n : Nat) : Nat := n * (n - 1) / 2

end JohnsonHalvedCubeSNFCore


