-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RatSheetCover_volume_eq_zero_of_hausdorff_2fd1727784fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:51.031259+00:00
-- url     : https://prove2.me/submissions/44f611de-bf2c-40e3-b795-b43e3ba00a8d

import Mathlib
import Definitions.hex_ed.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatSheetCover
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_75.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalOpenMapping
import Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelOpenMapping
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_6d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PRatSheetCover
import Theorems.hex_7c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_finrank_real_fin_complex_38f03af1dd53
import Theorems.hex_80.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_finrank_real_fin_complex_ead260cab016


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open GroundTheory.Heights₂.Heights.RatSheetCover
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.RatSheetCover
theorem _root_.solution {S : Set (Fin d → ℂ)} (h : μH[((2 * d : ℕ) : ℝ)] S = 0) :
    volume S = 0 := by
  rw [← SheetOnlyNull.finrank_real_fin_complex] at h
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _ h
end GroundTheory.Heights₂.Heights.RatSheetCover
