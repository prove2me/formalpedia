-- Prove2me | Definitions.hex_37.hex_10.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_VacShiftOf
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_VacShiftOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:51.185687+00:00
-- url     : https://prove2.me/theorems/3710f7a8-5fae-5cd7-9752-94cfa06bb913
-- title:
--   Vac Shift Of
-- statement:
--   Definitions and structural lemmas for Vac Shift Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/VacShiftOf.lean

import Definitions.hex_34.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ConeFactorisationOfCodimensionTwo
import Definitions.hex_1e.hex_05.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_KAtCompact
import Definitions.hex_61.hex_cb.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FinSpan
import Definitions.hex_4a.hex_26.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealId0
import Definitions.hex_b7.hex_f0.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubMain
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
end PositivityTheory.ThKG.Loc.Cone
end


