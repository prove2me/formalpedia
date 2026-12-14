-- Prove2me | Definitions.hex_bd.hex_40.Def_DSubmissionCubeAlgebra2
-- name    : DSubmissionCubeAlgebra2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:20:18.419938+00:00
-- url     : https://prove2.me/theorems/bd409295-10b7-54be-9127-6fe672e3107e
-- title:
--   D module Submission.Cube.Algebra
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9c.hex_e2.Def_DSubmissionAdaptiveNativeMiddleLayer
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false

/-! # Full-cube subset sums: the abstract algebra

Design skeleton for the 2.2076 grade layer (research/adaptive_dft/grouped_edge_rise.md).

Over a ring `R` acting on a module `M`, a commuting family `Q : ι → R` gives the
weighted subset sums
* `up c x X   = ∑_{Y ⊆ X} c^{|X \ Y|} Q_{X \ Y} x_Y`   (ascending, step weight `c Q_j`),
* `down x Y   = ∑_{X ⊇ Y} Q_{X \ Y} x_X`                (descending),
* `gradeSign x S = (-1)^{|S|} x_S`.
For involutions, `up 1 ∘ gradeSign ∘ down ∘ up (-1)` sends `x` to `S ↦ Q_ι x_{Sᶜ}`
(`three_pass`). This is `Zᵗ D Z (Zᵗ)⁻¹` of the note, a tensor product of the
single-symbol identity `[[I,0],[Q,I]] diag(I,-I) [[I,Q],[0,I]] [[I,0],[-Q,I]] = [[0,Q],[Q,0]]`.

Edge-ordered execution: `runRows c es x` processes a list of single-symbol edges in
order, adding `c • Q_j` times the current source row to the destination row.
`runRows_paths` expands the result over time-increasing paths, counted by
`pathCount`. When every interval has exactly one rising path (`Rising`), the
result is the subset sum (`runRows_up`, `runRows_down`). -/

namespace Cube.Algebra
open Finset

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [AddCommGroup M] [Module R M]
variable (Q : ι → R) (hc : ∀ i j, Commute (Q i) (Q j))

/-- Product of the queries of a subset (order irrelevant). -/
abbrev word (S : Finset ι) : R := AdaptiveDFT.MiddleLayer.word Q hc S

/-- Ascending weighted subset sum with integer step weight `c`. -/
def up (c : ℤ) (x : Finset ι → M) (X : Finset ι) : M :=
  ∑ Y ∈ X.powerset, (c ^ (X \ Y).card) • (word Q hc (X \ Y) • x Y)

/-- Descending weighted subset sum. -/
def down (x : Finset ι → M) (Y : Finset ι) : M :=
  ∑ X ∈ univ.filter (fun X => Y ⊆ X), word Q hc (X \ Y) • x X

/-- The grade sign `(-1)^{|S|}`. -/
def gradeSign (x : Finset ι → M) (S : Finset ι) : M := ((-1 : ℤ) ^ S.card) • x S

/-- The three subset-sum passes in temporal order: ascending with `-Q`,
descending with `Q`, grade sign, ascending with `Q`. -/
def threePass (x : Finset ι → M) : Finset ι → M :=
  up Q hc 1 (gradeSign (down Q hc (up Q hc (-1) x)))

/-! The statements `three_pass` (the physical product `threePass Q hc x S = word Q hc univ • x Sᶜ`)
and `up_neg` (`up Q hc (-1) x = gradeSign (up Q hc 1 (gradeSign x))`) were removed; proved as
`three_pass_proof` and `up_neg_proof` in `Submission/Cube/AlgebraProofs.lean`. -/

/-! ## Edge-ordered execution -/

/-- A single-symbol edge of the Boolean lattice. `up = true`: `src → insert sym src`;
`up = false`: `src → src.erase sym`. -/
structure Edge (ι : Type*) where
  src : Finset ι
  sym : ι
  up : Bool

variable {Q hc}

def Edge.dst (e : Edge ι) : Finset ι := if e.up then insert e.sym e.src else e.src.erase e.sym

/-- A valid edge changes its source by exactly its symbol. -/
def Edge.Valid (e : Edge ι) : Prop := if e.up then e.sym ∉ e.src else e.sym ∈ e.src

variable (Q)

/-- One sequential event: `x_dst += c • Q_sym • x_src`. -/
def stepRows (c : ℤ) (e : Edge ι) (x : Finset ι → M) : Finset ι → M :=
  Function.update x e.dst (x e.dst + c • (Q e.sym • x e.src))

/-- The sequential edge-ordered algorithm. -/
def runRows (c : ℤ) (es : List (Edge ι)) (x : Finset ι → M) : Finset ι → M :=
  es.foldl (fun y e => stepRows Q c e y) x

/-- Number of paths `S → T` whose edges occur in increasing list order. -/
def pathCount (es : List (Edge ι)) : Finset ι → Finset ι → ℕ :=
  es.foldl (fun N e => fun S T => N S T + if T = e.dst then N S e.src else 0)
    (fun S T => if S = T then 1 else 0)

variable (hc)

/-! Statement removed (path expansion `runRows_paths`); proved as `runRows_paths_proof` in
`Submission/Cube/AlgebraProofs.lean`. -/

/-- The rising-path property for an upward list: exactly one rising path for
every interval `S ⊆ T`, none otherwise. -/
def RisingUp (es : List (Edge ι)) : Prop :=
  ∀ S T, pathCount es S T = if S ⊆ T then 1 else 0

def RisingDown (es : List (Edge ι)) : Prop :=
  ∀ S T, pathCount es S T = if T ⊆ S then 1 else 0

/-! Statements removed: `runRows_up`, `runRows_down` (the rising edge lists compute the subset
sums) are proved as `runRows_up_proof`, `runRows_down_proof` in
`Submission/Cube/AlgebraProofs.lean`; the composite `three_runs` (and `threePass_signed`) followed
from them and were removed with them. -/

end Cube.Algebra


