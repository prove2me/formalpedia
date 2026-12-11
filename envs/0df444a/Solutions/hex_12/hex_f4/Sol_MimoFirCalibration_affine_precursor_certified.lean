-- Prove2me | solution 1 for MimoFirCalibration.affine_precursor_certified
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T20:59:53.769826+00:00
-- url     : https://prove2.me/submissions/379d0f52-ab7c-4302-8845-6ecea8fdc235

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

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
  first
    | (simp only [mat2Sym, vec2Eq, mat2MulVec, mat2Add, mat2Scale, mat2Mul, qEq, qSub, qAdd, qNeg, qMul, qMk, qOne, qZero, qOfInt]; decide)
    | (simp only [mat3Sym, vec3Eq, mat3MulVec, dot3, qEq, qSub, qAdd, qNeg, qMul, qMk, qOne, qZero, qOfInt]; decide)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mat2Sym, mat3Sym, vec2Eq, vec3Eq, mat2MulVec, mat3MulVec, dot3, mat2Add, mat2Scale, mat2Mul, qEq, qSub, qAdd, qNeg, qMul, qMk, qOne, qZero, qOfInt] <;> decide)
    | (intro y; simp only [mat3ComposeLinear, mat3QuadPoly, firEntryPoly, evalQPoly, qPolyComposeLinear, qEq, qAdd, qMul, qMk, qOne, qZero, qOfInt, qNeg, qSub, B0_d3, B1_d3, B2_d3, C0_d3, C1_d3, C2_d3]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind)
