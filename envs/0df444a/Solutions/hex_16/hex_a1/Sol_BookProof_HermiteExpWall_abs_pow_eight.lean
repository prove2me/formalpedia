-- Prove2me | solution 1 for BookProof.HermiteExpWall.abs_pow_eight
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:03:15.194991+00:00
-- url     : https://prove2.me/submissions/3fec3194-f170-4e64-a2e6-3efd038e981d

-- Generated from ChapterHermiteExpWall.lean — solution of BookProof.HermiteExpWall.abs_pow_eight
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteExpWall




open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (t : ℝ) : |t| ^ 8 = t ^ 8 := by

  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
