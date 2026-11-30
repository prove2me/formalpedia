-- Prove2me | solution 1 for BookProof.YangMillsAbelianNoGap.norm_bigP_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T12:08:40.356705+00:00
-- url     : https://prove2.me/submissions/9e6a7744-2ca1-4d26-a5f4-018f45085fbc

-- Generated from ChapterYangMillsAbelianNoGap.lean — solution of BookProof.YangMillsAbelianNoGap.norm_bigP_sq
import Mathlib
import Definitions.hex_b5.hex_02.Def_ChapterYangMillsAbelianNoGap
import Theorems.hex_e2.hex_e5.Thm_BookProof_YangMillsAbelianNoGap_norm_pgLp_sq
import Theorems.hex_2f.hex_15.Thm_BookProof_YangMillsAbelianNoGap_realCoeff_bigP
import Theorems.hex_8d.hex_c2.Thm_BookProof_YangMillsAbelianNoGap_gaussInt_bigP
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
import Definitions.hex_08.hex_84.Def_ChapterSqueezedGaussStates
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.YangMillsAbelianNoGap




open MvPolynomial MeasureTheory
open BookProof.HermiteProductCore BookProof.GaussCoordCombo BookProof.SqueezedGaussStates
open BookProof.YangMillsHermite BookProof.FarisLavine BookProof.HermiteGalerkin

noncomputable section

variable {d : ℕ}

variable {d : ℕ}
variable (vf : Fin d → ℝ) (Mf : Fin d → ℕ)

set_option maxHeartbeats 1000000 in
theorem solution :
    ‖pgLp (bigP vf Mf)‖ ^ 2 = (∏ j, facS vf Mf j) * (Real.sqrt (2 * Real.pi)) ^ d := norm_pgLp_sq (realCoeff_bigP vf Mf) (gaussInt_bigP vf Mf)
