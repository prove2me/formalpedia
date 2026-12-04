-- Prove2me | Definitions.hex_c2.hex_01.Def_NearlyOptimalListLabeling_Execution
-- name    : NearlyOptimalListLabeling_Execution
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T21:02:31.359094+00:00
-- url     : https://prove2.me/theorems/c20147d6-0c2c-5ed5-af98-9a9d343b5dbc
-- title:
--   Online See-Saw execution, placements, and work
-- statement:
--   The execution starts from a balanced tree. It handles one insertion at a time. A segment due for a reset is recreated from its existing keys before handling the next request to that segment. A branch starting a new window updates its child capacities and rebuilds both child subtrees with their existing key sets. The current insertion then follows the pivot rule until it reaches a leaf.
--
--   The execution records all ended and active subproblems, the path of each insertion, and the resulting physical placements. A reset or rebuild is charged the size of the affected interval. Leaf charges count the insertion and changed positions. The correctness predicate requires that every recorded array represent exactly the sorted keys of the corresponding prefix and that the accounting dominate its move count.
--
--   **Formalization note.** The child intervals in Appendix B are corrected to adjacent complementary intervals with ideal lengths $m_\pi/2-Q$ and $m_\pi/2+Q$. The root uses the lifetime tally. Appendix B tests the window tally, which resets. Due maintenance runs immediately before the next local arrival, so a trace that stops at a boundary pays only for maintenance it uses.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §§4–5 and Appendix B, pp. 4–9. https://arxiv.org/pdf/2405.00807v1#page=5

import Definitions.hex_c1.hex_01.Def_NearlyOptimalListLabeling_Tree

open scoped ENNReal

namespace NearlyOptimalListLabeling

structure ChargeBreakdown where
  rebuild : ℕ := 0
  reset : ℕ := 0
  tiny : ℕ := 0
  expensive : ℕ := 0

def ChargeBreakdown.add (a b : ChargeBreakdown) : ChargeBreakdown :=
  ⟨a.rebuild + b.rebuild, a.reset + b.reset, a.tiny + b.tiny, a.expensive + b.expensive⟩

def ChargeBreakdown.ordinary (a : ChargeBreakdown) : ℕ := a.rebuild + a.reset + a.tiny

def ChargeBreakdown.total (a : ChargeBreakdown) : ℕ := a.ordinary + a.expensive

structure Update where
  tree : ActiveTree
  retired : List Episode := []
  work : ChargeBreakdown := {}
  visited : List EpisodeId := []

namespace ActiveTree

/-- Round the ideal left capacity down and give the complement to the right child. -/
noncomputable def leftCapacity (size : ℕ) (q : ℝ) : ℕ :=
  max 1 (min (size - 1) ⌊(size : ℝ) / 2 - q⌋₊)

noncomputable def resetIfDue (p : Tuning) (fuel now : ℕ) (tree : ActiveTree) : PMF Update :=
  let s := tree.segment
  if p.quota s.capacity ≤ s.arrivals.length then
    (create p fuel (s.restart now)).map fun fresh =>
      { tree := fresh, retired := tree.episodes, work := { reset := s.capacity } }
  else pure { tree := tree }

noncomputable def rebuildIfDue (p : Tuning) (fuel now : ℕ) (tree : ActiveTree) : PMF Update :=
  match tree with
  | .fork s k pivot left right =>
    let E := s.experiment p pivot
    let w := E.width k
    if s.arrivals.length ≠ 0 ∧ s.arrivals.length % w = 0 then
      let q := E.arraySkew k (s.arrivals.length / w)
      let lsize := leftCapacity s.capacity q
      let l := s.descend false now s.offset lsize left.segment.keys
      let r := s.descend true now (s.offset + lsize) (s.capacity - lsize) right.segment.keys
      (create p fuel l).bind fun freshLeft =>
        (create p fuel r).map fun freshRight =>
          { tree := .fork s k pivot freshLeft freshRight
            retired := left.episodes ++ right.episodes
            work := { rebuild := s.capacity } }
    else pure { tree := tree }
  | .leaf .. | .exhausted .. => pure { tree := tree }

private def prependWork (first second : Update) : Update :=
  { second with retired := first.retired ++ second.retired, work := first.work.add second.work }

noncomputable def insert (p : Tuning) (leaf : LeafRule) (now key : ℕ) :
    ℕ → ActiveTree → PMF Update
  | 0, tree => pure { tree := .exhausted tree.segment, retired := tree.episodes }
  | fuel + 1, tree =>
    (resetIfDue p (fuel + 1) now tree).bind fun reset =>
      (rebuildIfDue p fuel now reset.tree).bind fun rebuilt =>
        let step : PMF Update := match rebuilt.tree with
          | .exhausted s => pure ({ tree := .exhausted s } : Update)
          | .leaf s expensive =>
            let inserted := s.add key
            let rank := (s.keys.filter (· < key)).length
            let cost := insertionCharge rank (leafPositions leaf s) (leafPositions leaf inserted)
            pure { tree := .leaf inserted expensive
                   visited := [s.id]
                   work := if expensive then { expensive := cost } else { tiny := cost } }
          | .fork s k pivot left right =>
            if goesRight pivot key then
              (insert p leaf now key fuel right).map fun u =>
                { u with tree := .fork (s.add key) k pivot left u.tree, visited := s.id :: u.visited }
            else
              (insert p leaf now key fuel left).map fun u =>
                { u with tree := .fork (s.add key) k pivot u.tree right, visited := s.id :: u.visited }
        step.map (prependWork reset ∘ prependWork rebuilt)

end ActiveTree

structure InsertionEvent where
  key : ℕ
  visited : List EpisodeId
  placement : List (ℕ × ℕ)
  work : ChargeBreakdown

structure Execution where
  active : ActiveTree
  retired : List Episode
  initialPlacement : List (ℕ × ℕ)
  events : List InsertionEvent

namespace Execution

def episodes (run : Execution) : List Episode := run.retired ++ run.active.episodes

def findEpisode (run : Execution) (id : EpisodeId) : Option Episode :=
  run.episodes.find? fun episode => decide (episode.segment.id = id)

def work (run : Execution) : ChargeBreakdown :=
  run.events.foldl (fun spent event => spent.add event.work) {}

noncomputable def step (p : Tuning) (leaf : LeafRule) (size : ℕ)
    (run : Execution) (key : ℕ) : PMF Execution :=
  (run.active.insert p leaf (run.events.length + 1) key (size + 1)).map fun update =>
    { active := update.tree
      retired := run.retired ++ update.retired
      initialPlacement := run.initialPlacement
      events := run.events ++ [⟨key, update.visited, update.tree.placement leaf, update.work⟩] }

noncomputable def law (p : Tuning) (leaf : LeafRule) (size : ℕ)
    (initial inserts : List ℕ) : PMF Execution :=
  let root : Segment := ⟨[], 0, none, 0, size, initial, []⟩
  let start := (ActiveTree.create p (size + 1) root).map fun tree =>
    ({ active := tree, retired := [], initialPlacement := tree.placement leaf, events := [] } :
      Execution)
  inserts.foldl (fun distribution key => distribution.bind fun run => run.step p leaf size key) start

noncomputable def averageWork (p : Tuning) (leaf : LeafRule) (size : ℕ)
    (initial inserts : List ℕ) (work : ChargeBreakdown → ℕ) : ℝ≥0∞ :=
  let costs := (law p leaf size initial inserts).map (fun run => work run.work)
  ∑' c : ℕ, costs c * c

def AdmissibleInput (m : ℕ) (initial inserts : List ℕ) : Prop :=
  initial.length = m / 4 ∧ inserts.length ≤ m / 4 ∧
    initial.Pairwise (· < ·) ∧ (initial ++ inserts).Nodup

def ValidPlacement (size : ℕ) (keys : List ℕ) (cells : List (ℕ × ℕ)) : Prop :=
  cells.map Prod.fst = keys.mergeSort (fun a b => decide (a ≤ b)) ∧
    ValidPositions size keys.length (cells.map Prod.snd)

def Correct (run : Execution) (size : ℕ) (initial inserts : List ℕ) : Prop :=
  ValidPlacement size initial run.initialPlacement ∧
    run.events.map InsertionEvent.key = inserts ∧
    ∀ i : Fin run.events.length,
      let event := run.events.get i
      let before := if i.val = 0 then run.initialPlacement
        else (run.events[i.val - 1]?.map InsertionEvent.placement).getD []
      let rank := (before.filter fun cell => cell.1 < event.key).length
      ValidPlacement size (initial ++ inserts.take (i.val + 1)) event.placement ∧
        insertionCharge rank (before.map Prod.snd) (event.placement.map Prod.snd) ≤ event.work.total

end Execution

end NearlyOptimalListLabeling


