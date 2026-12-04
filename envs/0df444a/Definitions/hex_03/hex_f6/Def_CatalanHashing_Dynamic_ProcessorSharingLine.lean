-- Prove2me | Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine
-- name    : CatalanHashing_Dynamic_ProcessorSharingLine
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T17:38:43.400236+00:00
-- url     : https://prove2.me/theorems/03f622cd-a434-5f4d-bd64-fd540ba797bf
-- title:
--   Finite processor sharing on the real line
-- statement:
--   A finite set of labeled jobs has fixed positive service sizes and one arrival time per job. For each active job the scheduler stores the absolute time it would finish if the population remained constant. At an arrival or departure it rescales each other active job’s remaining time by the ratio of the new population to the old one. After processing all arrivals and departures, it records the departure vector and its reflection in time.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, Appendix B, Observation B.2 and the event-order argument of Lemma B.3, adapted to finite processor sharing on the line. https://arxiv.org/html/2611.05235v1#A2

import Mathlib

open MeasureTheory Matrix
open scoped Classical ENNReal
namespace CatalanHashing.Dynamic.ProcessorSharingLine
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rescale the outstanding completion forecasts about the event time and translate the event coordinate. -/
def event (s : Finset ι) (j : ι) (r offset : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i => if i = j then v i + offset else if i ∈ s then v j + r*(v i - v j) else v i

/-- When a job arrives, other active jobs slow by this factor. -/
noncomputable def up (k : ℕ) : ℝ := if k = 0 then 1 else ((k:ℝ)+1)/k

/-- An unarrived coordinate is its arrival time, an active coordinate is its forecast completion with no further events, and a completed coordinate is its actual departure time. -/
noncomputable def transition (size : ι → ℝ) (s : Finset ι) (j : ι) :
    (ι → ℝ) → (ι → ℝ) :=
  if j ∈ s then event (s.erase j) j (up (s.erase j).card)⁻¹ 0
  else event s j (up s.card) ((s.card+1:ℕ) * size j)

/-- An arrival adds a job to service. A departure removes it. -/
def toggle (s : Finset ι) (j : ι) : Finset ι :=
  if j ∈ s then s.erase j else insert j s

/-- Apply the affine event updates along a fixed sequence of labels. -/
noncomputable def runPath (size : ι → ℝ) : List ι → Finset ι → (ι → ℝ) → (ι → ℝ)
  | [],_ => id
  | j::js,s => runPath size js (toggle s j) ∘ transition size s j

/-- Select a least event time among eligible labels, breaking ties by the fixed enumeration. -/
noncomputable def chooseEvent (s : Finset ι) (v : ι → ℝ) : Option ι :=
  s.toList.find? (fun j => decide (∀ i ∈ s, v j ≤ v i))

/-- Generate the ordered events of the line schedule; each label appears once for arrival and once for departure. -/
noncomputable def trace (size : ι → ℝ) : ℕ → Finset ι → Finset ι → (ι → ℝ) → List ι
  | 0,_,_,_ => []
  | n+1,s,p,v =>
    match chooseEvent (s ∪ p) v with
    | none => []
    | some j => j :: trace size n (toggle s j) (p.erase j) (transition size s j v)

/-- The complete event sequence from an empty queue on the real line. -/
noncomputable def lineOrder (size v : ι → ℝ) := trace size (2*Fintype.card ι) ∅ Finset.univ v

/-- Actual departure times when every job arrives once on the real line, starting empty. -/
noncomputable def lineDepartures (size v : ι → ℝ) := runPath size (lineOrder size v) ∅ v

/-- Arrival vector of the time-reversed line schedule. -/
noncomputable def lineReverse (size v : ι → ℝ) := -lineDepartures size v

end CatalanHashing.Dynamic.ProcessorSharingLine


