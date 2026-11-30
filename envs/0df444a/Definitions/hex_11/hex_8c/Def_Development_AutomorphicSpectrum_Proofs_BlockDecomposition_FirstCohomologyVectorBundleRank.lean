-- Prove2me | Definitions.hex_11.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyVectorBundleRank
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyVectorBundleRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:07.61172+00:00
-- url     : https://prove2.me/theorems/118c011f-de63-5324-a2c8-b3c8385a00c0
-- title:
--   First Cohomology Vector Bundle Rank
-- statement:
--   Definitions and structural lemmas for First Cohomology Vector Bundle Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyVectorBundleRank.lean

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_IsPullbackH2Structure
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
end GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle


