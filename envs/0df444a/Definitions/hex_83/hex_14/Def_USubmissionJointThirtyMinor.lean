-- Prove2me | Definitions.hex_83.hex_14.Def_USubmissionJointThirtyMinor
-- name    : USubmissionJointThirtyMinor
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:21:39.986362+00:00
-- url     : https://prove2.me/theorems/8314915e-57d4-50e6-a726-14310f1bc010
-- title:
--   U module Submission.JointThirtyMinor
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_65.hex_92.Def_USubmissionJointThirtyDefs

namespace GridRefinement.JointThirty

open Set Submodule Matrix

/-- A finite family of independent columns admits an invertible square row
minor, indexed by the original column type. No numerical rank is assumed. -/
theorem exists_det_row_minor {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    (h : LinearIndependent K M.col) :
    ∃ s : n → m, Function.Injective s ∧ (M.submatrix s id).det ≠ 0 := by
  classical
  obtain ⟨ι, s, hsi, hspan, hrow⟩ := exists_linearIndependent' K M.row
  let : Finite ι := Finite.of_injective _ hsi
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = Fintype.card n := by
    calc
      Fintype.card ι = (M.submatrix s id).rank :=
        (LinearIndependent.rank_matrix (M := M.submatrix s id) hrow).symm
      _ = M.rank := by
        rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
        exact congrArg (fun p : Submodule K (n → K) => Module.finrank K p) hspan
      _ = Fintype.card n := by
        rw [← Matrix.rank_transpose M]
        exact LinearIndependent.rank_matrix (M := Mᵀ) h
  let e : n ≃ ι := Fintype.equivOfCardEq hcard.symm
  refine ⟨s ∘ e, hsi.comp e.injective, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  apply Matrix.Nonsingular.of_linearIndependent_row
  exact hrow.comp e e.injective

end GridRefinement.JointThirty


