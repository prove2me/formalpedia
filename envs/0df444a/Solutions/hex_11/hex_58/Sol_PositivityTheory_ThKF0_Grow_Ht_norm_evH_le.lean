-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.norm_evH_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:06.71222+00:00
-- url     : https://prove2.me/submissions/2e6caac7-bcd9-4090-bb55-3f4a6c5b4bf0

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {a : AF F} {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, ‖evInf F w a‖ ≤ c) : ‖evH a‖ ≤ c := by
  refine max_le ((pi_norm_le_iff_of_nonneg hc).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg hc).2 fun w => ?_)
  · exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).norm_map_of_map_zero (map_zero _)
      (evInf F w.1 a)).trans_le (h w.1)
  · exact ((InfinitePlace.Completion.isometry_extensionEmbedding w.1).norm_map_of_map_zero (map_zero _)
      (evInf F w.1 a)).trans_le (h w.1)
end PositivityTheory.ThKF0.Grow.Ht
