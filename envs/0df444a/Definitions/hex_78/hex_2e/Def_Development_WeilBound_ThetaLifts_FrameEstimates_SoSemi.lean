-- Prove2me | Definitions.hex_78.hex_2e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SoSemi
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_SoSemi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:45:08.13083+00:00
-- url     : https://prove2.me/theorems/782e3652-9cda-5bf8-b04a-b09328d8a959
-- title:
--   So Semi
-- statement:
--   Definitions and structural lemmas for So Semi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SoSemi.lean

import Definitions.hex_0f.hex_bf.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatSumRedH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.ThKEst
end


