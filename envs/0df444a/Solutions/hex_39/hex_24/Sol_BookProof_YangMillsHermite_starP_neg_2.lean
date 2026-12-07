-- Prove2me | solution 2 for BookProof.YangMillsHermite.starP_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:20.729479+00:00
-- url     : https://prove2.me/submissions/72ab0c66-5235-4c09-ad46-6fac6796f6ac

-- Generated from ChapterYangMillsHermite.lean — theorem BookProof.YangMillsHermite.starP_neg
import Mathlib
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension BookProof.HashimotoShiftInvert

noncomputable section

variable {d : ℕ}
theorem solution (p : MvPolynomial (Fin d) ℂ) : starP (-p) = -starP p := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
