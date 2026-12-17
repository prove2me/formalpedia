-- Prove2me | Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProperNormalFlagSchemeOfAffineCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProperNormalFlagSchemeOfAffineCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:24:11.698477+00:00
-- url     : https://prove2.me/theorems/ce20fc2c-66c1-582f-bd8d-e4b000897941
-- title:
--   Exists Proper Normal Flag Scheme Of Affine Cover
-- statement:
--   Definitions and structural lemmas for Exists Proper Normal Flag Scheme Of Affine Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProperNormalFlagSchemeOfAffineCover.lean

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_5a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPluckerFlagEmbeddingOfProjectiveBaseStatement
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellsGlueLocallyClosedPluckerProductStatement
import Definitions.hex_f7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactNormalNoetherianOfFlagCellCoverStatement
import Definitions.hex_b5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageIUnionOpensEqRangeFlagCellsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
namespace GlobalTheory.FlagMod.FieldFlag
end GlobalTheory.FlagMod.FieldFlag


