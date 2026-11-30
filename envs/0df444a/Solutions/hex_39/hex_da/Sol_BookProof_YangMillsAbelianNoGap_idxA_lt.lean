-- Prove2me | solution 1 for BookProof.YangMillsAbelianNoGap.idxA_lt
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T12:09:42.206467+00:00
-- url     : https://prove2.me/submissions/9fb5f7f7-4acd-422d-847f-49433a653160

-- Generated from ChapterYangMillsAbelianNoGap.lean — solution of BookProof.YangMillsAbelianNoGap.idxA_lt
import Mathlib
import Definitions.hex_b5.hex_02.Def_ChapterYangMillsAbelianNoGap
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
import Definitions.hex_08.hex_84.Def_ChapterSqueezedGaussStates
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsAbelianNoGap




open MvPolynomial MeasureTheory
open BookProof.HermiteProductCore BookProof.GaussCoordCombo BookProof.SqueezedGaussStates
open BookProof.YangMillsHermite BookProof.FarisLavine BookProof.HermiteGalerkin

noncomputable section

variable {d : ℕ}

variable {d : ℕ}
variable (vf : Fin d → ℝ) (Mf : Fin d → ℕ)

set_option maxHeartbeats 1000000 in
theorem solution (j : Fin 3) (a : Fin 8) : ((idxA j a : Fin 99) : ℕ) < 27 := by

  have hj : (j : ℕ) < 3 := j.isLt
  have ha : (a : ℕ) < 8 := a.isLt
  simp only [idxA]
  omega
