-- Prove2me | Definitions.hex_d8.hex_ba.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_SmallAnyOf
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_SmallAnyOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:04.19299+00:00
-- url     : https://prove2.me/theorems/d8ba656e-947e-5d3d-a76b-12df555b7de6
-- title:
--   Small Any Of
-- statement:
--   Definitions and structural lemmas for Small Any Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/SmallAnyOf.lean

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKG.Tow
end PositivityTheory.ThKEnd.Comp
end


