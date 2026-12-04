-- Prove2me | Definitions.hex_eb.hex_6c.Def_CatalanHashing_Dynamic_FairSojourn
-- name    : CatalanHashing_Dynamic_FairSojourn
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T17:11:03.706211+00:00
-- url     : https://prove2.me/theorems/eb6c1247-56e0-5387-a4d5-94c8578aae75
-- title:
--   Fair-sojourn Catalan hashing with virtual processor-sharing priorities
-- statement:
--   This module defines the static table used in Theorem 7.5. Cut the cyclic array just after an empty cell. Place each job at its continuous arrival time relative to that cut, retaining the fractional part of its hash. While $k$ jobs are active, the virtual service clock advances by $1/k$ per unit of wall time. A job of length $s$ arriving at virtual time $v$ receives finish tag $v+s$. The finite sweep over arrivals advances the clock through the intervening completions and records the tags in order.
--
--   The jobs are placed in increasing finish-tag order with the mission's existing bottom-up Catalan placement. Each item's physical home is its canonical integer cell. Positive and negative lookups use the same static query procedure as the ARCH theorem.
-- source:
--   Alex Conway, Hanna Komlós, William Kuszmaul. Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§7.3–7.4, pp. 28–30, especially Theorem 7.5 on p. 29. https://arxiv.org/html/2611.05235v1#S7.SS4

import Definitions.hex_fe.hex_9b.Def_CatalanHashing_Dynamic_Static

/-!
# Fair-sojourn Catalan hashing

The virtual processor-sharing clock advances by the amount of service received by
each active job. A job arriving when the clock reads `v` finishes when it reaches
`v + len x`. Sorting these finish tags therefore gives the departure order used
in Sections 7.3–7.4 of Conway, Komlós, and Kuszmaul, arXiv:2611.05235v1.
-/

namespace CatalanHashing.Dynamic.FairSojourn

open scoped Classical

variable {ι : Type*}

/-- Start a lap at the boundary following an empty cell of the rounded table.
At load below one such a cell exists. No job arrives in that cell, and delaying
the rounded arrivals to their real positions delays the end of the preceding
workload by at most one cell. Thus the continuous queue can start empty here. -/
noncomputable def lapStart [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    (c : ι → Fin m) : Fin m :=
  match (List.finRange m).find? (fun j => decide (¬ loadOccupied len c j)) with
  | some j => shift j 1
  | none => 0

/-- Arrival relative to the cut, in cell-time units. Keep the fractional hash
for scheduling. At the null endpoint `u = 1`, use the start of the model's
capped canonical cell. -/
noncomputable def arrival {m : ℕ} [NeZero m] (cut : Fin m) (u : unitInterval) : ℝ :=
  (cdist cut (canonical m u) : ℝ) + Int.fract ((m : ℝ) * (u : ℝ))

/-- Advance the virtual clock by `elapsed` units of wall time, given the
nondecreasing finish tags of all earlier arrivals. Skip completed tags. While
`k` jobs are active, increasing the clock by `d` takes `k * d` units of time.
The clock stays at its last value while the server is idle. -/
noncomputable def advance (v elapsed : ℝ) : List ℝ → ℝ
  | [] => v
  | f :: fs =>
    if f ≤ v then advance v elapsed fs else
      let k : ℝ := (fs.length + 1 : ℕ)
      let untilFinish := k * (f - v)
      if elapsed ≤ untilFinish then v + elapsed / k
      else advance f (elapsed - untilFinish) fs

/-- State at the most recent arrival, including all finish tags in departure order. -/
structure Clock (ι : Type*) where
  time : ℝ
  virtualTime : ℝ
  finishes : List (ι × ℝ)

/-- Advance to one arrival and insert its virtual finish tag. -/
noncomputable def admitJob (len : ι → ℕ) (arr : ι → ℝ) (s : Clock ι) (x : ι) : Clock ι :=
  let t := arr x
  let v := advance s.virtualTime (t - s.time) (s.finishes.map Prod.snd)
  let jobs := List.orderedInsert (fun a b : ι × ℝ => a.2 ≤ b.2) (x, v + len x) s.finishes
  ⟨t, v, jobs⟩

/-- Earliest virtual PS departure first. Equal arrival times use the fixed
enumeration, and insertion into the finish list resolves equal finish tags. -/
noncomputable def priority [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    (h : ι → unitInterval) : List ι :=
  let cut := lapStart m len (fun x => canonical m (h x))
  let arr := fun x => arrival cut (h x)
  let arrivals := (Finset.univ : Finset ι).toList.mergeSort (fun x y => decide (arr x ≤ arr y))
  let schedule := arrivals.foldl (admitJob len arr) (⟨0, 0, []⟩ : Clock ι)
  schedule.finishes.map Prod.fst

/-- The FSCH table places words in priority order, using the static model's
canonical cells and bottom-up construction. -/
noncomputable def table [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    (h : ι → unitInterval) : Occupancy m ι :=
  bottomUp len (fun y => canonical m (h y)) (priority m len h)

/-- Number of cells scanned for a stored item or for an absent key with hash `u`. -/
noncomputable def scanCost [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    (h : ι → unitInterval) (target : Option ι) (u : unitInterval) : ℕ :=
  queryCost len (fun y => canonical m (h y)) (table m len h) target (canonical m u)

end CatalanHashing.Dynamic.FairSojourn


