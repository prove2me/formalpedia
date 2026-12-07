-- Prove2me | Definitions.hex_15.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaSeriesModerateGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaSeriesModerateGrowth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:21.638957+00:00
-- url     : https://prove2.me/theorems/15deb612-60ae-5c96-af1f-f5c505675be5
-- title:
--   Mixed Model Theta Series Moderate Growth
-- statement:
--   Definitions and structural lemmas for Mixed Model Theta Series Moderate Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelThetaSeriesModerateGrowth.lean

import Mathlib
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRestrictedHeisenbergWeilTranslateAtZerStatement
import Definitions.hex_0d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaTermsSummableHeightBoundStatement
import Definitions.hex_32.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergWordsWeilOperatorSupNormPolynomialGrowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixedSeriesGrowth
end GlobalTheory.MixedSeriesGrowth
end


