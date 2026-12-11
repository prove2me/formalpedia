-- Prove2me | solution 2 for MimoFirCalibration.affine_precursor_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:00:18.873912+00:00
-- url     : https://prove2.me/submissions/8902a758-ba07-4a45-964f-45074426c1bf

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_83.hex_3e.Thm_MimoFirCalibration_qEq_of_qEqb

open MimoFirCalibration

theorem solution :
    let A : Mat2 := ((qMk 4 5, qMk 1 5), (qMk 1 5, qMk 3 10))
    let B : Mat2 := ((qMk 2 5, qMk (-2) 5), (qMk (-2) 5, qMk 9 10))
    mat2Sym A ∧ mat2Sym B ∧
    vec2Eq (mat2MulVec (mat2Add A (mat2Scale (qMk 1 2) B)) (qOne, qZero)) (qOne, qZero) ∧
    vec2Eq (mat2MulVec (mat2Add A B) (qOne, qOne)) (qOne, qOne) ∧
    qEq (qSub (mat2Mul A B).1.2 (mat2Mul B A).1.2) (qMk (-1) 10) ∧
    (61 * 10000 < 782 * 782) ∧
    (81 * 41 < 61 * 61) := by
  refine ⟨rfl, rfl,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          qEq_of_qEqb (by decide), by decide, by decide⟩
