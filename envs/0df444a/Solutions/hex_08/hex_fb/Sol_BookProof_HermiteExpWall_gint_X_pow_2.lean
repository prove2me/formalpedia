-- Prove2me | solution 2 for BookProof.HermiteExpWall.gint_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:05:00.511584+00:00
-- url     : https://prove2.me/submissions/b0b38165-7c16-432c-b76f-a6091f1a6e2a

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.gint_X_pow
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteCore
open BookProof.HermiteProductCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section
theorem solution (k : ℕ) : gint ((Polynomial.X : Polynomial ℝ) ^ k) = gaussMoment k := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
