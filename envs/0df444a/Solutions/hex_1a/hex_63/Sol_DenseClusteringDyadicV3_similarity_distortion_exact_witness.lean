-- Prove2me | solution 1 for DenseClusteringDyadicV3.similarity_distortion_exact_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:51:23.500412+00:00
-- url     : https://prove2.me/submissions/3d725261-96ac-48d7-b38f-2af50893b634

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (r g : Int) :
    let A : Mat2 := ⟨1, g, 0, 1⟩
    let Ainv : Mat2 := ⟨1, -g, 0, 1⟩
    let D : Mat2 := ⟨r, 0, 0, -r⟩
    let S := Mat2.mul (Mat2.mul A D) Ainv
    (Mat2.mul A Ainv = Mat2.id) ∧
    (S = ⟨r, -2 * g * r, 0, -r⟩) ∧
    (Mat2.mul S S = Mat2.smul (r * r) Mat2.id) ∧
    (normSq2 (Mat2.apply S 0 1) = r * r * (1 + 4 * g * g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Mat2.mul Mat2.id; simp; omega
  · unfold Mat2.mul; simp; grind
  · unfold Mat2.mul Mat2.smul Mat2.id; simp; grind
  · unfold Mat2.mul normSq2 dot2 Mat2.apply; simp; grind
