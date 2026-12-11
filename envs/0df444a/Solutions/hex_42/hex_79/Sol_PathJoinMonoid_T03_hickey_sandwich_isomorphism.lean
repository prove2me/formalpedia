-- Prove2me | solution 1 for PathJoinMonoid.T03_hickey_sandwich_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:28:54.451629+00:00
-- url     : https://prove2.me/submissions/3d9509ee-923b-4cc4-a38e-4d2d1364e224

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
import Theorems.hex_be.hex_10.Thm_PathJoinMonoid_T01_mat_mul_assoc

open PathJoinMonoid

theorem solution (x y : Mat2) :
    psi (sandwich x y) = mul (psi x) (psi y) := by
  unfold psi sandwich
  rw [T01_mat_mul_assoc, T01_mat_mul_assoc]
