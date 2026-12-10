-- Prove2me | Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialPullbackGivesUnitCocycle
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialPullbackGivesUnitCocycle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:29:36.268319+00:00
-- url     : https://prove2.me/theorems/15454e18-c789-571e-aafd-29b3c7f0a398
-- title:
--   Trivial Pullback Gives Unit Cocycle
-- statement:
--   Definitions and structural lemmas for Trivial Pullback Gives Unit Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TrivialPullbackGivesUnitCocycle.lean

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_f3.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMulTrInv
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.FewEq
open GlobalTheory.AbLaw (rs)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.FewEq
open GlobalTheory.SmallExtLift
end GlobalTheory.CompanionTheory.FewEq


