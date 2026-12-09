-- Prove2me | Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT
-- name    : HelmGearSNFCore_85MSNT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T22:40:23.271927+00:00
-- url     : https://prove2.me/theorems/61981ef3-5173-511d-a58b-7eb72ff9986f
-- title:
--   Core Lean 4 Definitions for Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivis
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HelmGearSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-4FXFTTSA2Q85MSNT`](https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean (definitions)

-- SPDX-License-Identifier: MIT
-- HelmGearSNFCore.lean: 16 scalar Lucas, Chebyshev & rank-balance lemmas for F160 (Helm H_n & Gear G_n)

namespace HelmGearSNFCore

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def chebR : Nat → Nat
  | 0 => 1
  | 1 => 5
  | k + 2 => 4 * chebR (k + 1) - chebR k

def chebUPrev : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => 4 * chebUPrev (k + 1) - chebUPrev k

end HelmGearSNFCore


