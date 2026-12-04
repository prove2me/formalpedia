-- Prove2me | Definitions.hex_d8.hex_c8.Def_NearlyOptimalListLabeling_History
-- name    : NearlyOptimalListLabeling_History
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T21:09:31.108626+00:00
-- url     : https://prove2.me/theorems/d8c84e6c-4f40-5eda-91cd-864726cf74da
-- title:
--   Uniform insertion paths in the history tree
-- statement:
--   First sample the See-Saw execution for a fixed nonempty insertion prefix. Then choose an insertion index uniformly and independently. The visited subproblem records give the path for that insertion, including the full lifetime data measured up to the end of the sampled execution.
--
--   At a branch, the path increment is obtained from that branch's local insertion sequence and sampled scale. Its stopped version suppresses increments from initially less than half occupied branches. Leaf and absent levels contribute zero. The law also defines the event that the path ends at an expensive leaf and the sum of stopped increments on any interval of levels.
--
--   **Formalization note.** The input is fixed and nonempty for path sampling. The uniform index is independent of the execution and refers to the supplied prefix run. A child lifetime fixes the parent's window and the routing side, which is the constancy needed for the conditioning in Corollary 15.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.2, pp. 10–16. https://arxiv.org/pdf/2405.00807v1#page=11

import Definitions.hex_c2.hex_01.Def_NearlyOptimalListLabeling_Execution

open scoped ENNReal
open MeasureTheory

namespace NearlyOptimalListLabeling

structure PathSample (length : ℕ) where
  run : Execution
  update : Fin length

namespace PathSample

def event {length : ℕ} (a : PathSample length) : Option InsertionEvent :=
  a.run.events[a.update.val]?

def episodeAt {length : ℕ} (a : PathSample length) (i : ℕ) : Option Episode := do
  let event ← a.event
  let id ← event.visited[i]?
  a.run.findEpisode id

def depth {length : ℕ} (a : PathSample length) : ℕ :=
  (a.event.map (fun event => event.visited.length)).getD 0

def endsExpensive {length : ℕ} (a : PathSample length) : Prop :=
  ∃ e, a.episodeAt (a.depth - 1) = some e ∧ e.kind = .expensive

/-- Recover the local insertion index by its key. Input keys are distinct. -/
def localIndex (s : Segment) (key : ℕ) : ℕ := s.arrivals.idxOf key

noncomputable def driftAt {length : ℕ} (a : PathSample length)
    (p : Tuning) (i : ℕ) : ℝ :=
  match a.event, a.episodeAt i with
  | some event, some ⟨s, .branch scale pivot⟩ =>
    let E := s.experiment p pivot
    let v := localIndex s event.key
    if hv : v < E.directions.length then E.drift scale ⟨v, hv⟩ else 0
  | _, _ => 0

noncomputable def stoppedDriftAt {length : ℕ} (a : PathSample length)
    (p : Tuning) (i : ℕ) : ℝ :=
  match a.episodeAt i with
  | some e => if e.segment.initialFree ≤ 1 / 2 then a.driftAt p i else 0
  | none => 0

noncomputable def sumDrifts {length : ℕ} (a : PathSample length)
    (p : Tuning) (first last : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc first last, a.stoppedDriftAt p i

/-- The distinguished index is uniform and independent of all algorithmic random choices. -/
noncomputable def law (p : Tuning) (leaf : LeafRule) (m : ℕ)
    (initial inserts : List ℕ) (nonempty : 0 < inserts.length) : PMF (PathSample inserts.length) :=
  letI : Nonempty (Fin inserts.length) := ⟨⟨0, nonempty⟩⟩
  (Execution.law p leaf m initial inserts).bind fun run =>
    (PMF.uniformOfFintype (Fin inserts.length)).map (PathSample.mk run)

instance {length : ℕ} : MeasurableSpace (PathSample length) := ⊤

noncomputable def measure (p : Tuning) (leaf : LeafRule) (m : ℕ)
    (initial inserts : List ℕ) (nonempty : 0 < inserts.length) :
    Measure (PathSample inserts.length) :=
  (law p leaf m initial inserts nonempty).toMeasure

end PathSample

end NearlyOptimalListLabeling


