-- Prove2me | Definitions.hex_85.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConjStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:25.187978+00:00
-- url     : https://prove2.me/theorems/85e5dcb0-de7d-559b-82c8-d4bca3139411
-- title:
--   Mean Real Torus Normalised Theta Mul Conj Statement
-- statement:
--   Definitions and structural lemmas for Mean Real Torus Normalised Theta Mul Conj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MeanRealTorusNormalisedThetaMulConjStatement.lean

import Mathlib
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConj
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical


