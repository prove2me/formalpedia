-- Prove2me | Definitions.hex_65.hex_92.Def_USubmissionJointThirtyDefs
-- name    : USubmissionJointThirtyDefs
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:21:06.2453+00:00
-- url     : https://prove2.me/theorems/65927835-bd11-5d40-8da7-da7dc998a850
-- title:
--   U module Submission.JointThirtyDefs
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_ff.hex_c4.Def_USubmissionUnitDistanceStatement

namespace GridRefinement.JointThirty

abbrev Edges := Fin 6 × Fin 5
abbrev Vertices := Fin 6 ⊕ Fin 5

def tree : Finset Edges :=
  {(0,3), (1,3), (2,4), (3,4), (4,0), (4,1), (5,2), (5,3), (5,4), (4,4)}

def bar {F : Type*} [Field F] (p q H U : F × F) : F :=
  (p.2 - q.2) * (H.1 - U.1) + (p.1 - q.1) * (H.2 - U.2)

def area {F : Type*} [Field F] (x y z : F × F) : F :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

def quad {F : Type*} [Field F] (c : Fin 6 → F) (x : F × F) : F :=
  c 0 + c 1 * x.1 + c 2 * x.2 + c 3 * x.1 ^ 2 + c 4 * x.1 * x.2 + c 5 * x.2 ^ 2

def OnLine {F : Type*} [Field F] {n : ℕ} [NeZero n] (x : Fin n → F × F) : Prop :=
  ∀ i, area (x 0) (x 1) (x i) = 0

def QuadClosure {F : Type*} [Field F] (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Prop :=
  ∀ c : Fin 6 → F,
    (∀ i : Fin 6, i.val < 4 → quad c (p i) = 0) →
    (∀ j : Fin 5, j.val < 3 → quad c (q j) = 0) →
    (∀ i, quad c (p i) = 0) ∧ (∀ j, quad c (q j) = 0)

def CoreData {F : Type*} [Field F] (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Prop :=
  Function.Injective (fun i => (p i).1) ∧ Function.Injective (fun j => (q j).1) ∧
  (∀ i j, (p i).1 ≠ (q j).1) ∧
  ((OnLine p ∧ ∀ j, area (p 0) (p 1) (q j) = 0) ∨
   ((∀ i i' j, i ≠ i' → area (p i) (p i') (q j) ≠ 0) ∧
    (∀ j j' i, j ≠ j' → area (q j) (q j') (p i) ≠ 0) ∧
    ((OnLine p ∧ OnLine q) ∨
     (OnLine p ∧ area (q 0) (q 1) (q 2) ≠ 0) ∨
     (area (p 0) (p 1) (p 2) ≠ 0 ∧ OnLine q) ∨
     (area (p 0) (p 1) (p 2) ≠ 0 ∧ area (q 0) (q 1) (q 2) ≠ 0 ∧ QuadClosure p q))))

def eqOnComplement {F : Type*} [Field F] (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Prop :=
  ∀ (H : Fin 6 → F × F) (U : Fin 5 → F × F),
    (∀ e : Edges, e ∉ tree → bar (p e.1) (q e.2) (H e.1) (U e.2) = 0) →
    ∀ i j, bar (p i) (q j) (H i) (U j) = 0

end GridRefinement.JointThirty


