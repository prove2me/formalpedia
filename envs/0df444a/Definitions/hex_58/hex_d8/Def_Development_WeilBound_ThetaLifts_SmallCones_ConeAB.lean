-- Prove2me | Definitions.hex_58.hex_d8.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeAB
-- name    : Development_WeilBound_ThetaLifts_SmallCones_ConeAB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:02.958053+00:00
-- url     : https://prove2.me/theorems/58d83d49-fb6d-56e5-8dae-f1f4a90b0d42
-- title:
--   Cone AB
-- statement:
--   Definitions and structural lemmas for Cone AB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ConeAB.lean

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_32.hex_45.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeCore
import Definitions.hex_4a.hex_86.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeLawAB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.ThKCT
end


