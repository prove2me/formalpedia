-- Prove2me | Definitions.hex_1d.hex_3f.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_RealVanishOf
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_RealVanishOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:12:41.960005+00:00
-- url     : https://prove2.me/theorems/1d3fe8d2-af45-5451-8709-9d8f779def28
-- title:
--   Real Vanish Of
-- statement:
--   Definitions and structural lemmas for Real Vanish Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/RealVanishOf.lean

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG PositivityTheory.ThKF GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical
end PositivityTheory.ThKEnd.Comp
end


