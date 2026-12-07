-- Prove2me | Definitions.hex_65.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaSeriesModerateGrowthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaSeriesModerateGrowthStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:58.533179+00:00
-- url     : https://prove2.me/theorems/6559dbdb-1079-5bc1-acad-f3d26cce53b8
-- title:
--   Mixed Model Theta Series Moderate Growth Statement
-- statement:
--   Definitions and structural lemmas for Mixed Model Theta Series Moderate Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelThetaSeriesModerateGrowthStatement.lean

import Mathlib
import Definitions.hex_15.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaSeriesModerateGrowth
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar


