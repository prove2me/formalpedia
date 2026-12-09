-- Prove2me | Definitions.hex_17.hex_58.Def_DynApproxIdx_Main_AnchorRecovery
-- name    : DynApproxIdx_Main_AnchorRecovery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:41:59.418331+00:00
-- url     : https://prove2.me/theorems/1758b48f-1f3f-59c4-88f1-8ce7ae93f4c7
-- title:
--   Descending marked-block recovery for approximate occurrence reporting
-- statement:
--   The recovery procedure initializes marked blocks from observed seed positions. It repeatedly removes the largest marked index, filters its extended-block results to its center, and marks the preceding index when the center is occupied. Recovery geometry requires sound seeds, coverage of right-isolated starts, and sound local windows that enumerate every center occurrence and intersect at most three consecutive blocks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Claim 9.1 and Reporting all approximate occurrences, pp. 47–48 (PDF pp. 49–50), lines 1912–21, 1954–75. The decreasing recursion uses text length plus one as safe fuel.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main

/-- After processing the largest marked block, enqueue its predecessor if it exists
and the center contains a match. -/
def nextMarked (i : ℕ) (center : ℕ → Finset ℕ) (pending : Finset ℕ) : Finset ℕ :=
  if 0 < i ∧ (center i).Nonempty then insert (i - 1) (pending.erase i) else pending.erase i

/-- The scan in §9 pops only marked blocks. The fuel bounds the number of decreasing
block indices and never causes an early stop when initialized with the text length plus one. -/
def markedWalk (center : ℕ → Finset ℕ) : ℕ → Finset ℕ → List ℕ
  | 0, _ => []
  | f + 1, pending =>
    if h : pending.Nonempty then
      let i := pending.max' h
      i :: markedWalk center f (nextMarked i center pending)
    else []

/-- Keep exactly the starts assigned to the center of the extended block. -/
def centralStarts (m : ℕ) (raw : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  (raw i).filter (fun a => a / m = i)

/-- The marked-block order, initialized by the blocks containing the supplied seeds. -/
def recoveryOrder (t m : ℕ) (seeds : Finset ℕ) (raw : ℕ → Finset ℕ) : List ℕ :=
  markedWalk (centralStarts m raw) (t + 1) (seeds.image (· / m))

/-- The local enumerator may return starts in any order. This representative permits
the physical machine to use any permutation of the concatenated center outputs. -/
noncomputable def recoveryOutput (t m : ℕ) (seeds : Finset ℕ) (raw : ℕ → Finset ℕ) : List ℕ :=
  (recoveryOrder t m seeds raw).flatMap (fun i => (centralStarts m raw i).toList)

/-- Isolated-right occurrences are among the seeds, and each local block enumerator
is sound, complete on the center, and contained in its three consecutive blocks. -/
structure RecoveryGeometry (t m : ℕ) (A seeds : Finset ℕ) (raw : ℕ → Finset ℕ) : Prop where
  positive : 0 < m
  bounded : ∀ a ∈ A, a ≤ t
  seeds_sound : seeds ⊆ A
  covers : ∀ a ∈ A, a ∈ seeds ∨ ∃ b ∈ A, a < b ∧ b < a + m
  raw_sound : ∀ i, raw i ⊆ A
  raw_near : ∀ i, ∀ a ∈ raw i, i ≤ a / m ∧ a / m ≤ i + 2
  center_complete : ∀ a ∈ A, a ∈ raw (a / m)

end DynApproxIdx.Main


