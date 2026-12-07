-- Prove2me | Definitions.hex_d0.hex_77.Def_Development_WeilBound_ThetaLifts_SmallCones_GenSmallOf
-- name    : Development_WeilBound_ThetaLifts_SmallCones_GenSmallOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:11.552711+00:00
-- url     : https://prove2.me/theorems/d077e158-cd11-5521-abff-fecc0fb28627
-- title:
--   Gen Small Of
-- statement:
--   Definitions and structural lemmas for Gen Small Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenSmallOf.lean

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_d8.hex_c5.Def_Development_WeilBound_ThetaLifts_SmallCones_IsoActFree
import Definitions.hex_58.hex_d8.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeAB
import Definitions.hex_2c.hex_c2.Def_Development_WeilBound_ThetaLifts_SmallCones_GenAnisoOf
import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.ThKCT
end


