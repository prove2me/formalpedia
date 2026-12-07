-- Prove2me | solution 2 for BookProof.YangMillsHermite.momOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:02.682196+00:00
-- url     : https://prove2.me/submissions/c17c6020-07b9-4e2b-9e8d-0b435f3b4b7c

-- Generated from ChapterYangMillsHermite.lean — theorem BookProof.YangMillsHermite.momOp_apply
import Mathlib
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension BookProof.HashimotoShiftInvert

noncomputable section

variable {d : ℕ}
theorem solution (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    momOp j p = (-Complex.I) • (pderiv j p - ((1 / 2 : ℝ) : ℂ) • (X j * p)) := by 
  rfl
