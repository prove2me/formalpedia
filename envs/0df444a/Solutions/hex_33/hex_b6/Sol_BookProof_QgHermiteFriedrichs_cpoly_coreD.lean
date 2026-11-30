-- Prove2me | solution 1 for BookProof.QgHermiteFriedrichs.cpoly_coreD
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T12:43:08.266988+00:00
-- url     : https://prove2.me/submissions/1004b70c-9a79-41af-b861-310b06d77206

-- Generated from ChapterQgHermiteFriedrichs.lean — solution of BookProof.QgHermiteFriedrichs.cpoly_coreD
import Mathlib
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Theorems.hex_28.hex_24.Thm_BookProof_QgHermiteFriedrichs_cpoly_mul
import Theorems.hex_c1.hex_d2.Thm_BookProof_QgHermiteFriedrichs_cpoly_X
import Theorems.hex_03.hex_3d.Thm_BookProof_QgHermiteFriedrichs_cpoly_C
import Theorems.hex_88.hex_0f.Thm_BookProof_QgHermiteFriedrichs_cpoly_pderiv
import Theorems.hex_08.hex_45.Thm_BookProof_QgHermiteFriedrichs_cpoly_sub
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
open BookProof.QgHermiteFriedrichs








open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.Starobinsky
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    cpoly (coreD j p) = coreD j (cpoly p) := by

  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by norm_num [Complex.ext_iff]
  unfold coreD
  rw [cpoly_sub, cpoly_pderiv, cpoly_mul, cpoly_mul, cpoly_X, cpoly_C, hhalf]
