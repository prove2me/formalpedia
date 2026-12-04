-- Prove2me | Definitions.hex_6c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFrameExtensionExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFrameExtensionExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:30:38.913436+00:00
-- url     : https://prove2.me/theorems/6c3e986a-105a-5655-b9ac-21d628def43a
-- title:
--   Integral Frame Extension Exists
-- statement:
--   Definitions and structural lemmas for Integral Frame Extension Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFrameExtensionExists.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_73.hex_62.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_MatchingNotVacuous
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagModelBaseChangeIntegralFramedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
noncomputable section
namespace GlobalTheory.FactorDepth.Extension
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.FactorDepth.Extension


