-- Prove2me | Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelParsevalThetaInnerProduct
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelParsevalThetaInnerProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:18.370029+00:00
-- url     : https://prove2.me/theorems/70dc9fa9-5388-5f77-9440-36629b0d24cc
-- title:
--   Mixed Model Parseval Theta Inner Product
-- statement:
--   Definitions and structural lemmas for Mixed Model Parseval Theta Inner Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelParsevalThetaInnerProduct.lean

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHomFundamentalDomainIsotropicSplitCoords
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_ac.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergThetaContinuousBoundedStatement
import Definitions.hex_95.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParsevalMixedModelIsotropicThetaProductStatement
import Definitions.hex_bb.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralParametricUnfoldRationalTranslatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MixParseval
end GlobalTheory.MixParseval
end


