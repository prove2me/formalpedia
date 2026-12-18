-- Prove2me | Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationModelFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationModelFiniteExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:29.030952+00:00
-- url     : https://prove2.me/theorems/d888b2f5-3a91-548d-86a5-6475f88e8b0f
-- title:
--   Exists Normalization Model Finite Extension
-- statement:
--   Definitions and structural lemmas for Exists Normalization Model Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalizationModelFiniteExtension.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_ab.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalFiniteModelOfExtension
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NormCover
open GlobalTheory.BplusDescent
end GlobalTheory.NormCover
namespace GlobalTheory.NormCover
open GlobalTheory.BplusDescent
end GlobalTheory.NormCover


