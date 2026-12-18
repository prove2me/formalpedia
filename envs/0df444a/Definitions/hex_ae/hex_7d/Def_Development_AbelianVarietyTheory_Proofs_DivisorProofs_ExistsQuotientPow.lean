-- Prove2me | Definitions.hex_ae.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientPow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:18:51.392509+00:00
-- url     : https://prove2.me/theorems/ae7d1235-b208-52b0-a622-1233bbc3c8a5
-- title:
--   Exists Quotient Pow
-- statement:
--   Definitions and structural lemmas for Exists Quotient Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientPow.lean

import Mathlib
import Definitions.hex_da.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelOn
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeMulNFiniteFlatSurjective
import Definitions.hex_34.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPNFaithfullyFlat
import Definitions.hex_5f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusQuasiInverseScaling
import Definitions.hex_49.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeQuotientByFiniteTranslations
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentEndomorphismQuotientGroupScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory.ZM GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TranslQuotientPow
end GlobalTheory.TranslQuotientPow


