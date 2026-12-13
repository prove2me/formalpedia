-- Prove2me | Definitions.hex_33.hex_de.Def_USubmissionJointThirtyBound
-- name    : USubmissionJointThirtyBound
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:47:14.771952+00:00
-- url     : https://prove2.me/theorems/33de8376-78df-58de-9e4c-7df1f208fc26
-- title:
--   U module Submission.JointThirtyBound
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_65.hex_ce.Def_USubmissionJointThirtyObstruction
import Definitions.hex_40.hex_85.Def_USubmissionJointThirtyClassification

namespace GridRefinement

universe u

namespace JointThirty

variable {F : Type u} [Field F] [CharZero F]

theorem exists_coreData_of_generalPosition (B : Subfield F) (P : GridPositions F 6 5)
    (h : GeneralPosition B P) : ∃ (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5)),
      CoreData (fun i => (P.z (σ i), P.w (σ i))) (fun j => (P.a (τ j), P.b (τ j))) := by
  cases h with
  | planePlane h => exact exists_coreData_of_planePlane B P h
  | planeCurve g hg hr h hd => exact exists_coreData_of_planeCurve P g hg hr h hd
  | curvePlane f hf fd hl h =>
    exact ⟨1, 1, cp_coreData_of_propagates B P hf fd hl h (cp_propagatesLeft_geom B P f hf fd hl h)⟩
  | curveCurve f g hf hg fd gd _ _ hl hr h _ _ =>
    exact ⟨1, 1, cc_coreData_of_propagates B P hf hg fd gd hl hr h
      (cc_propagatesLeft_geom B P f g hf hg fd hl hr h)
      (cc_propagatesRight B P (cp_f_ne_zero hf) hg gd hl hr h)⟩

end JointThirty

end GridRefinement


