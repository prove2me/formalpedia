-- Prove2me | Definitions.hex_c1.hex_01.Def_NearlyOptimalListLabeling_Tree
-- name    : NearlyOptimalListLabeling_Tree
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T20:57:10.049158+00:00
-- url     : https://prove2.me/theorems/c101aa11-e554-5dfd-8b60-f756920a696a
-- title:
--   Active See-Saw subproblems and balanced creation
-- statement:
--   A subproblem occupies one contiguous interval. Its identity consists of its binary address and its creation time. Its record holds the initial items and the insertions received so far. A branch chooses a new random scale and uses the largest key initially assigned to its left child as its pivot. The pivot remains fixed for that lifetime. An empty left side sends requests right.
--
--   Balanced creation divides the slots and keys between the two children as evenly as possible. It creates a leaf when the initial occupied fraction exceeds $3/4$ or the capacity is at most $\lfloor 2^{\sqrt{\log_2 n}}\rfloor$. A leaf's local layout is computed from its rank history and shifted by its offset in the original array.
--
--   **Formalization note.** Allocation rounds the left key count and space down and gives the right child the remainder. The density test takes precedence over the tiny-size test, and expensive leaves use the strict $>3/4$ threshold from §4. Empty-left routing uses the convention in Appendix B, footnote 9.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §4 and Appendix B, pp. 4–7. https://arxiv.org/pdf/2405.00807v1#page=5

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows
import Definitions.hex_d2.hex_56.Def_NearlyOptimalListLabeling_Leaves

namespace NearlyOptimalListLabeling

structure Tuning where
  n : ℕ
  alphaConstant : ℝ
  betaConstant : ℝ

namespace Tuning

noncomputable def alpha (p : Tuning) : ℝ := p.alphaConstant * logLog p.n ^ 2

noncomputable def beta (p : Tuning) : ℝ := p.betaConstant * logLog p.n ^ 2

noncomputable def maxScale (p : Tuning) : ℕ := ⌊2 * logLog p.n⌋₊

noncomputable def tinySize (p : Tuning) : ℕ := ⌊(2 : ℝ) ^ Real.sqrt (logSize p.n)⌋₊

/-- Round the smallest window once, so each coarser window splits exactly in two. -/
noncomputable def base (p : Tuning) (size : ℕ) : ℕ :=
  max 1 ⌊(size : ℝ) / (p.alpha * (2 : ℝ) ^ p.maxScale)⌋₊

noncomputable def quota (p : Tuning) (size : ℕ) : ℕ :=
  windowWidth (p.base size) p.maxScale 0

def admissible (p : Tuning) : Prop :=
  0 < p.maxScale ∧ 600 ≤ p.beta ∧ 1000 * p.maxScale ≤ p.beta ∧ 100 * p.beta ≤ p.alpha

end Tuning

/-- A binary address and the global clock at which this subproblem was created. -/
abbrev EpisodeId := List Bool × ℕ

structure Segment where
  address : List Bool
  born : ℕ
  parent : Option EpisodeId
  offset : ℕ
  capacity : ℕ
  initial : List ℕ
  arrivals : List ℕ

namespace Segment

def id (s : Segment) : EpisodeId := (s.address, s.born)

def keys (s : Segment) : List ℕ :=
  (s.initial ++ s.arrivals).mergeSort (fun a b => decide (a ≤ b))

def add (s : Segment) (key : ℕ) : Segment := { s with arrivals := s.arrivals ++ [key] }

def restart (s : Segment) (now : ℕ) : Segment :=
  { s with born := now, initial := s.keys, arrivals := [] }

def descend (s : Segment) (right : Bool) (now offset size : ℕ)
    (keys : List ℕ) : Segment :=
  ⟨s.address ++ [right], now, some s.id, offset, size, keys, []⟩

noncomputable def initialFree (s : Segment) : ℝ :=
  1 - (s.initial.length : ℝ) / s.capacity

noncomputable def finalFree (s : Segment) : ℝ :=
  1 - (s.initial.length + s.arrivals.length : ℕ) / (s.capacity : ℝ)

end Segment

/-- The pivot remains fixed for the lifetime of a branch. An empty left side sends right. -/
def goesRight (pivot : Option ℕ) (key : ℕ) : Bool :=
  match pivot with
  | none => true
  | some largestLeft => decide (largestLeft < key)

noncomputable def Segment.experiment (s : Segment) (p : Tuning)
    (pivot : Option ℕ) : WindowExperiment :=
  ⟨s.capacity, s.initial.length, p.base s.capacity, p.maxScale, p.beta,
    s.arrivals.map (goesRight pivot)⟩

inductive NodeKind where
  | tiny
  | expensive
  | branch (scale : ℕ) (pivot : Option ℕ)
  | exhausted
  deriving DecidableEq

structure Episode where
  segment : Segment
  kind : NodeKind

inductive ActiveTree where
  | leaf (segment : Segment) (expensive : Bool)
  | fork (segment : Segment) (scale : ℕ) (pivot : Option ℕ) (left right : ActiveTree)
  | exhausted (segment : Segment)

namespace ActiveTree

def segment : ActiveTree → Segment
  | .leaf s _ | .fork s _ _ _ _ | .exhausted s => s

def episodes : ActiveTree → List Episode
  | .leaf s expensive => [⟨s, if expensive then .expensive else .tiny⟩]
  | .fork s k pivot left right => ⟨s, .branch k pivot⟩ :: (left.episodes ++ right.episodes)
  | .exhausted s => [⟨s, .exhausted⟩]

def insertionRanks (keys : List ℕ) : List ℕ → List ℕ
  | [] => []
  | key :: rest =>
    (keys.filter (· < key)).length :: insertionRanks (key :: keys) rest

def leafPositions (leaf : LeafRule) (s : Segment) : List ℕ :=
  leaf s.capacity s.initial.length (insertionRanks s.initial s.arrivals)

/-- Cells are given in key order, with absolute rather than segment-relative positions. -/
def placement (leaf : LeafRule) : ActiveTree → List (ℕ × ℕ)
  | .leaf s _ =>
    s.keys.zip ((leafPositions leaf s).map (s.offset + ·))
  | .fork _ _ _ left right => left.placement leaf ++ right.placement leaf
  | .exhausted _ => []

/-- Allocate a balanced tree and sample one independent scale per newly allocated branch. -/
noncomputable def create (p : Tuning) : ℕ → Segment → PMF ActiveTree
  | 0, s => pure (.exhausted s)
  | fuel + 1, s =>
    if 4 * s.initial.length > 3 * s.capacity then pure (.leaf s true)
    else if s.capacity ≤ p.tinySize then pure (.leaf s false)
    else
      let itemsLeft := s.initial.length / 2
      let slotsLeft := s.capacity / 2
      let leftKeys := s.initial.take itemsLeft
      let rightKeys := s.initial.drop itemsLeft
      let left := s.descend false s.born s.offset slotsLeft leftKeys
      let right := s.descend true s.born (s.offset + slotsLeft) (s.capacity - slotsLeft) rightKeys
      (scaleLaw p.maxScale).bind fun k =>
        (create p fuel left).bind fun l =>
          (create p fuel right).map fun r => .fork s k.val leftKeys.getLast? l r

end ActiveTree

end NearlyOptimalListLabeling


