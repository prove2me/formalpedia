-- Prove2me | Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:47:44.710277+00:00
-- url     : https://prove2.me/theorems/4f226c72-6aa5-5b57-be5c-606bc07da3a1
-- title:
--   Flag Potential Block Decomposition
-- statement:
--   Definitions and structural lemmas for Flag Potential Block Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPotentialBlockDecomposition.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_b8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtension
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPullDensePartOfPullSection
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrincipalObjectDescendsLargeSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
namespace GlobalTheory.UPel.HT.ES.PIsogExt
end GlobalTheory.UPel.HT.ES.PIsogExt


