-- Prove2me | Definitions.hex_65.hex_b9.Def_HL_Counting
-- name    : HL_Counting
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:26:37.190323+00:00
-- url     : https://prove2.me/theorems/65b9ba4d-be00-5fac-b8f5-a487683cde45
-- title:
--   k-subsets and pairs of k-subsets with j common nodes
-- statement:
--   For a finite set $V$ defines the $k$-subsets of $V$ (`subsets`), the node sets of the $k$-subgraphs, and the ordered pairs $(K, L)$ of $k$-subsets with exactly $j$ nodes in common (`pairsWith`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Counting.lean

import Mathlib

open Finset

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-subsets of the node set: the node sets of the `k`-subgraphs. -/
abbrev subsets (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (Finset V) :=
  powersetCard k univ

/-- The ordered pairs `(K, L)` of `k`-subsets with exactly `j` nodes in common. -/
abbrev pairsWith (V : Type*) [Fintype V] [DecidableEq V] (k j : ℕ) :
    Finset (Finset V × Finset V) :=
  {p ∈ subsets V k ×ˢ subsets V k | #(p.1 ∩ p.2) = j}

end HollandLeinhardt


