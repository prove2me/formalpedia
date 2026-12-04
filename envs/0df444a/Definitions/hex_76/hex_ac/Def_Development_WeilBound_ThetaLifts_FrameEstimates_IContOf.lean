-- Prove2me | Definitions.hex_76.hex_ac.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IContOf
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_IContOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:59:54.587562+00:00
-- url     : https://prove2.me/theorems/76ac384b-b2bd-51da-b5c1-375244c24212
-- title:
--   ICont Of
-- statement:
--   Definitions and structural lemmas for ICont Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IContOf.lean

import Definitions.hex_d7.hex_b2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomContinuous
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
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


