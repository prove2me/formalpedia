-- Prove2me | Definitions.hex_84.hex_09.Def_USubmissionJointThirtyLabels
-- name    : USubmissionJointThirtyLabels
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:29:03.959095+00:00
-- url     : https://prove2.me/theorems/8409ac0d-a62f-56c4-93dc-f20f46d248b6
-- title:
--   U module Submission.JointThirtyLabels
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_2d.hex_34.Def_USubmissionJointThirtyDifferential
import Definitions.hex_6b.hex_f2.Def_USubmissionJointThirtyRadicals

namespace GridRefinement.JointThirty

open OAI.UnitDistances.DifferentialSystem

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {P : GridPositions F 6 5} {l : Fin 6 → Fin 5 → F}

def labelRoot (l : Fin 6 → Fin 5 → F) (e : Edges) : F := (l e.1 e.2)⁻¹ - l e.1 e.2

variable [CharZero F]

lemma labelRoot_sq (B : Subfield F)
    (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹)
    (e : Edges) : labelRoot l e ^ 2 = (gridRadK B P e : F) := by
  have hl : l e.1 e.2 ≠ 0 := fun h => ht e.1 e.2 (h ▸ isAlgebraic_zero)
  rw [gridRadK_coe]
  exact edge_radicand hl (hd e.1 e.2)

lemma gridRad_ne_zero (B : Subfield F)
    (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹)
    (e : Edges) : gridRad P e ≠ 0 := by
  rw [← gridRadK_coe B P e, ← labelRoot_sq B ht hd e]
  exact pow_ne_zero _ (root_ne_zero (ht e.1 e.2))

end GridRefinement.JointThirty


