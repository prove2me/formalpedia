-- Prove2me | Definitions.hex_af.hex_a1.Def_Development_WeilBound_ThetaLifts_TowerModels_WeilExOf
-- name    : Development_WeilBound_ThetaLifts_TowerModels_WeilExOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:48:55.316313+00:00
-- url     : https://prove2.me/theorems/afa1f774-fc3b-5a41-b3a5-4663aed8b082
-- title:
--   Weil Ex Of
-- statement:
--   Definitions and structural lemmas for Weil Ex Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/WeilExOf.lean

import Definitions.hex_64.hex_9d.Def_Development_WeilBound_ThetaLifts_TowerModels_DetHerm
import Definitions.hex_a3.hex_82.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_dd.hex_c6.Def_Development_WeilBound_ThetaLifts_TowerModels_Hypotheses2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
end PositivityTheory.ThKG.Tow
end


