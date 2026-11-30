-- Prove2me | Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:22:54.683031+00:00
-- url     : https://prove2.me/theorems/e4a8de4e-ef1c-4421-baad-984ce9347ab2
-- title:
--   Is Add Haar Measure Hausdorff Measure Euclidean Space Co
-- statement:
--   Definitions and structural lemmas for Is Add Haar Measure Hausdorff Measure Euclidean Space Co, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo.lean

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Measure
noncomputable section
theorem finrank_real_euclideanSpace_complex (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  rw [((EuclideanSpace.equiv (Fin d) ℂ).toLinearEquiv.restrictScalars ℝ).finrank_eq]
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
instance isAddHaarMeasure_hausdorffMeasure_euclideanSpace_complex (d : ℕ) :
    (μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).IsAddHaarMeasure := by
  have := isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℂ (Fin d))
  rwa [finrank_real_euclideanSpace_complex] at this
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


