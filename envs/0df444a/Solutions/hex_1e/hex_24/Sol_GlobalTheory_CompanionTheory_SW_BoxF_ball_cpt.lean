-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.ball_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:52:14.911656+00:00
-- url     : https://prove2.me/submissions/c3f96cac-ab6f-43fb-a80d-2b70e3f8c95e

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (w : InfinitePlace F) (r : ℝ) : IsCompact (Metric.closedBall (0 : w.Completion) r) := by
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  have hc := hi.isClosedEmbedding
  rw [← hi.preimage_closedBall]
  exact hc.isCompact_preimage (isCompact_closedBall _ _)
end GlobalTheory.CompanionTheory.SW.BoxF
