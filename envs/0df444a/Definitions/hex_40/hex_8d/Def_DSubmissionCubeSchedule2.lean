-- Prove2me | Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2
-- name    : DSubmissionCubeSchedule2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:34:14.40433+00:00
-- url     : https://prove2.me/theorems/408d2b20-139c-5c19-ae77-8c7b78640a4c
-- title:
--   D module Submission.Cube.Schedule
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_bd.hex_40.Def_DSubmissionCubeAlgebra2
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.Sort

set_option autoImplicit false

/-! # The prefix-height edge order, local runs and event flags

Design skeleton (research/adaptive_dft/grouped_edge_rise.md, sections
"Prefix heights give a unique rising path" and "Counting and building the runs").

Symbols are `Fin m`; a vertex is a subset `Y`, stored at row `mask Y`.
The upward edge adding `i ∉ Y` has key `(h(Y,i), i mod 2, i, mask Y)` with
`h(Y,i) = 2|Y ∩ [0,i)| - i - |Y|`, encoded lexicographically as one natural
number `key`. `upEdges m` is the list of all `m 2^(m-1)` upward edges sorted by
`key`; `downEdges m` reverses the list and every edge.

Per vertex `S`, the incident edges in list order have orientations
(`true` = outgoing). `runs es S` is the number of maximal constant blocks.
`events es` decorates each edge with the three flags the executor reads:
`srcStart` (first event of an outgoing run at the source), `dstStart` and
`dstEnd` (first and last event of an incoming run at the destination). -/

namespace Cube.Schedule
open Finset Cube.Algebra
noncomputable section

variable (m : ℕ)

def mask (Y : Finset (Fin m)) : ℕ := ∑ i ∈ Y, 2 ^ i.val

/-- `|Y ∩ [0,i)|`. -/
def below (Y : Finset (Fin m)) (i : Fin m) : ℕ := (Y.filter (· < i)).card

/-- Primary label of the upward edge adding `i` to `Y`. -/
def height (Y : Finset (Fin m)) (i : Fin m) : ℤ := 2 * (below m Y i : ℤ) - i.val - Y.card

/-- Lexicographic key `(h + 2m, i mod 2, i, mask)` as one number (`h ≥ -2m`). -/
def key (Y : Finset (Fin m)) (i : Fin m) : ℕ :=
  ((((height m Y i + 2 * m).toNat * 2 + i.val % 2) * m + i.val) * 2 ^ m) + mask m Y

/-- All upward edges, sorted by key. -/
def upEdges : List (Edge (Fin m)) :=
  (((univ : Finset (Finset (Fin m) × Fin m)).filter (fun p => p.2 ∉ p.1)).toList.mergeSort
      (fun p q => decide (key m p.1 p.2 ≤ key m q.1 q.2))).map
    (fun p => ⟨p.1, p.2, true⟩)

/-- Reverse an edge. -/
def Edge.flip {ι : Type*} [DecidableEq ι] (e : Edge ι) : Edge ι := ⟨e.dst, e.sym, !e.up⟩

/-- The descending schedule: reversed order, reversed edges. -/
def downEdges : List (Edge (Fin m)) := (upEdges m).reverse.map Edge.flip

/-! Statements removed: `upEdges_valid`, `downEdges_valid`, `upEdges_up`, `downEdges_up`,
`upEdges_length`, `pathCount_reverse`, `upEdges_rising` and `downEdges_rising` are proved as
`<name>_proof` in `Submission/Cube/ScheduleProofs.lean`. -/

/-! ## Local runs -/

/-- Orientation of an edge at a vertex: `some true` outgoing, `some false` incoming. -/
def orient {ι : Type*} [DecidableEq ι] (S : Finset ι) (e : Edge ι) : Option Bool :=
  if e.src = S then some true else if e.dst = S then some false else none

def incident {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) (S : Finset ι) : List Bool :=
  es.filterMap (orient S)

/-- Number of maximal runs of one orientation at `S`. -/
def runs {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) (S : Finset ι) : ℕ :=
  ((incident es S).destutter (· ≠ ·)).length

/-- The prefix walk `H_i = 2|S ∩ [0,i)| - i`, `0 ≤ i ≤ m`. -/
def walk (S : Finset (Fin m)) (i : ℕ) : ℤ := 2 * ((S.filter (·.val < i)).card : ℤ) - i

def walkMax (S : Finset (Fin m)) : ℤ := ((range (m + 1)).image (walk m S)).max' (by simp)
def walkMin (S : Finset (Fin m)) : ℤ := ((range (m + 1)).image (walk m S)).min' (by simp)

/-! Statements removed: `runs_le_range`, `runs_down` and `total_runs`
(`∑ S, runs (upEdges m) S ≤ 2 ^ m * (8 * Nat.sqrt m + 12)`) are proved as `<name>_proof` in
`Submission/Cube/RunsProofs.lean`. -/

/-! ## Event flags -/

/-- An edge with the flags the executor reads. -/
structure Event (ι : Type*) where
  edge : Edge ι
  srcStart : Bool
  dstStart : Bool
  dstEnd : Bool

def lastOrient {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) (n : ℕ) (S : Finset ι) :
    Option Bool := ((es.take n).filterMap (orient S)).getLast?

def nextOrient {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) (n : ℕ) (S : Finset ι) :
    Option Bool := ((es.drop (n + 1)).filterMap (orient S)).head?

def events {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) : List (Event ι) :=
  es.mapIdx fun n e =>
    ⟨e, decide (lastOrient es n e.src ≠ some true), decide (lastOrient es n e.dst ≠ some false),
      decide (nextOrient es n e.dst ≠ some false)⟩

/-! Statement removed (`starts_add_ends`: source preparations plus destination finishes are
the local runs); proved as `starts_add_ends_proof` in `Submission/Cube/EventsProofs.lean`. -/

end
end Cube.Schedule


