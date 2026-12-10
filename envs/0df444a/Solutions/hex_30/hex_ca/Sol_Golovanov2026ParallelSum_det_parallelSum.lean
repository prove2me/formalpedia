-- Prove2me | solution 1 for Golovanov2026ParallelSum.det_parallelSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:46:55.495581+00:00
-- url     : https://prove2.me/submissions/814691ff-ebb7-4dda-8825-df9450daac51

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution {m : ℕ} {R : Type*} [CommRing R] (A C : Matrix (Fin m) (Fin m) R)
    (hS : IsUnit (A + C).det) : (A * (A + C)⁻¹ * C).det * (A + C).det = A.det * C.det := by
  have h : (A + C)⁻¹.det * (A + C).det = 1 := by
    rw [Matrix.det_nonsing_inv]
    obtain ⟨u, hu⟩ := hS
    rw [← hu]; simp
  rw [Matrix.det_mul, Matrix.det_mul]
  calc A.det * (A + C)⁻¹.det * C.det * (A + C).det
      = A.det * C.det * ((A + C)⁻¹.det * (A + C).det) := by ring
    _ = A.det * C.det := by rw [h, mul_one]

