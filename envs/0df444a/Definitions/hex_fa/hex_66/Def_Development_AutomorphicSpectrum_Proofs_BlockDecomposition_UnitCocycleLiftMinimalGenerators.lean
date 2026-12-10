-- Prove2me | Definitions.hex_fa.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitCocycleLiftMinimalGenerators
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitCocycleLiftMinimalGenerators
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T11:42:57.897479+00:00
-- url     : https://prove2.me/theorems/fa66c1e0-174b-5531-bc9a-c850ec13b8f8
-- title:
--   Unit Cocycle Lift Minimal Generators
-- statement:
--   Definitions and structural lemmas for Unit Cocycle Lift Minimal Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitCocycleLiftMinimalGenerators.lean

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_f3.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMulTrInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.FewEq
open GlobalTheory.AbLaw (rs)
namespace GlobalTheory.CompanionTheory.FewEq
end GlobalTheory.CompanionTheory.FewEq


