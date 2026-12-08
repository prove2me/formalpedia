-- Prove2me | Definitions.hex_7d.hex_97.Def_Prove2MeBlazsikLemonsRainbowBlocks
-- name    : Prove2MeBlazsikLemonsRainbowBlocks
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:03:32.877649+00:00
-- url     : https://prove2.me/theorems/7d979eef-8b2f-5137-89cb-db02d346d360
-- title:
--   Rainbow weak colorings for hypergraphs with no one-point intersections — definitions
-- statement:
--   Every vertex belongs to exactly one block and each block has the specified size. Weak coloring requires two differently colored vertices in each edge. Rainbow means the restriction to each entire block is a bijection.
-- source:
--   Blázsik and Lemons, Conjecture 3.1, independent edge class with prescribed rainbow blocks, https://arxiv.org/abs/2406.12118

import Mathlib

namespace Prove2MeBlazsikLemonsRainbowBlocks

def EqualPartition {V : Type*} (b : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ B ∈ P, B.card=b) ∧ ∀ v : V, ∃! B : Finset V, B ∈ P ∧ v ∈ B

end Prove2MeBlazsikLemonsRainbowBlocks


