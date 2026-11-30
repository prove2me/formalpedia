-- Prove2me | solution 1 for BookProof.ChapterSolidHarmonic.contDiff_cylTerm
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T15:02:50.9907+00:00
-- url     : https://prove2.me/submissions/3fb8dd52-d403-4c95-8275-d858dd3f0078

-- Generated from ChapterSolidHarmonic.lean — solution of BookProof.ChapterSolidHarmonic.contDiff_cylTerm
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Theorems.hex_bb.hex_c0.Thm_BookProof_ChapterSolidHarmonicTools_contDiff_normSqPow
import Theorems.hex_28.hex_ef.Thm_BookProof_ChapterSolidHarmonicTools_contDiff_rclmPow
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
open BookProof.ChapterSolidHarmonic




open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem solution (e : E) (j m : ℕ) :
    ContDiff ℝ 2 fun y : E => (⟪e, y⟫_ℝ) ^ j * (‖y‖ ^ 2) ^ m := (contDiff_rclmPow (innerCLM E e) j).mul (contDiff_normSqPow m)
