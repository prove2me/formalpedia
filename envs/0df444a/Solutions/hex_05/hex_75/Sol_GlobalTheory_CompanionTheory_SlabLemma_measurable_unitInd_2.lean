-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SlabLemma.measurable_unitInd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:07.892565+00:00
-- url     : https://prove2.me/submissions/2b731404-b1c5-4380-b622-807b10a7e024

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SlabStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabLemma
theorem solution : Measurable unitInd := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold unitInd; first | fun_prop | continuity | measurability | simp_all | aesop)
