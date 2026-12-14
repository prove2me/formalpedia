-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:20.804917+00:00
-- url     : https://prove2.me/submissions/018d0030-d2da-458f-8b29-b29d2594060a

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.PrincipalizationRules
theorem solution (B : PrincipalizationRules.{u}) :
    B.inputLevelData 0 = trivialOrderReductionData.{u} := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold B.inputLevelData; try unfold trivialOrderReductionData; first | rfl | simp_all | ring | omega | grind | aesop)
