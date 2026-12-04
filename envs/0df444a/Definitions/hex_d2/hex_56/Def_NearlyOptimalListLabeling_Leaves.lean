-- Prove2me | Definitions.hex_d2.hex_56.Def_NearlyOptimalListLabeling_Leaves
-- name    : NearlyOptimalListLabeling_Leaves
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T20:44:58.301447+00:00
-- url     : https://prove2.me/theorems/d2560ff9-3d10-59a6-b74a-2d22abb9f70e
-- title:
--   Classical leaf procedure and its relabeling cost
-- statement:
--   A deterministic leaf procedure accepts a capacity, an initial item count, and the ranks of the insertions processed so far. It returns one local slot per present item, in item order. The initial layout places initial rank $i$ at $\lfloor im/s\rfloor$ for $s$ items in $m$ slots. Each insertion costs one plus the number of surviving items whose local slots change.
--
--   The interface asks for valid placements on all local prefixes with occupancy at most $4m/5$. It also asks for a common $O(\log^2 m)$ amortized bound from this start. The paper instantiates the leaf procedure with the classical sparse-table algorithm of Itai, Konheim, and Rodeh.
--
--   **Formalization note.** The interface uses the $4/5$ ceiling established by Proposition 5 and chooses the slots $\lfloor im/s\rfloor$ for preloaded rank $i$ among $s$ items. Rank inputs satisfy $r_i\le s+i$. These conditions specify the leaf instance used by See-Saw.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §4 and reference [39], p. 4. https://arxiv.org/pdf/2405.00807v1#page=5

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem

namespace NearlyOptimalListLabeling

open OnlineListLabeling

/-- A leaf starts from an even placement and handles requests given by successive ranks.
The rule receives only the already processed local prefix, in chronological order. -/
abbrev LeafRule := ℕ → ℕ → List ℕ → List ℕ

def evenPlacement (m s : ℕ) : List ℕ :=
  (List.range s).map fun i => i * m / s

def ValidPositions (m s : ℕ) (positions : List ℕ) : Prop :=
  positions.length = s ∧ positions.Pairwise (· < ·) ∧ ∀ j ∈ positions, j < m

def ValidRanks (s : ℕ) (ranks : List ℕ) : Prop :=
  ∀ i : Fin ranks.length, ranks.get i ≤ s + i.val

noncomputable def insertionCharge (rank : ℕ) (before after : List ℕ) : ℕ :=
  1 + ((List.range before.length).filter fun i =>
    before[i]? != after[if i < rank then i else i + 1]?).length

noncomputable def LeafRule.work (leaf : LeafRule) (m s : ℕ) (ranks : List ℕ) : ℕ :=
  ∑ i : Fin ranks.length,
    insertionCharge (ranks.get i) (leaf m s (ranks.take i.val))
      (leaf m s (ranks.take (i.val + 1)))

def LeafRule.valid (leaf : LeafRule) : Prop :=
  (∀ m s, leaf m s [] = evenPlacement m s) ∧
    ∀ m s ranks, ValidRanks s ranks → 5 * (s + ranks.length) ≤ 4 * m →
      ValidPositions m (s + ranks.length) (leaf m s ranks)

def LeafRule.efficient (leaf : LeafRule) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m s ranks, ValidRanks s ranks → 5 * (s + ranks.length) ≤ 4 * m →
    (leaf.work m s ranks : ℝ) ≤ C * ranks.length * logSize m ^ 2

end NearlyOptimalListLabeling


