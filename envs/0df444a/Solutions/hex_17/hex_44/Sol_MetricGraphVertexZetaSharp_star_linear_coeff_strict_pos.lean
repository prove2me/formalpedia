-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.star_linear_coeff_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:28:38.093186+00:00
-- url     : https://prove2.me/submissions/f47c7b06-7c49-4023-8b12-ce3222ac4e9b

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 1) :
    3 * d * d + 2 > 3 * d := by
  have hsq : d * d >= d := by
    calc d * d >= d * 1 := Nat.mul_le_mul_left d hd
    _ = d := Nat.mul_one d
  have h3 : 3 * d * d = 3 * (d * d) := Nat.mul_assoc 3 d d
  omega
