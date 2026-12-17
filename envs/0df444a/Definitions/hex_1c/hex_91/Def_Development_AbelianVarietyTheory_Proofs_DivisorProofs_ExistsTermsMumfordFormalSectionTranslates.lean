-- Prove2me | Definitions.hex_1c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsMumfordFormalSectionTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsMumfordFormalSectionTranslates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:51:52.849488+00:00
-- url     : https://prove2.me/theorems/1c913c79-37f0-5b0c-b9f2-7327a9170dac
-- title:
--   Exists Terms Mumford Formal Section Translates
-- statement:
--   Definitions and structural lemmas for Exists Terms Mumford Formal Section Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTermsMumfordFormalSectionTranslates.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarsInt
import Definitions.hex_ac.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedTwistedGeneratorOfFactorStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordTermTranslateNormalisedGeneratorStatement
import Definitions.hex_41.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSectionRelatedAtZeroShiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
noncomputable section
namespace GlobalTheory.TwFam
end GlobalTheory.TwFam


