-- Prove2me | Definitions.hex_0d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyRankOverField
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyRankOverField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:54:30.360572+00:00
-- url     : https://prove2.me/theorems/0d05548b-0eb6-587f-8d85-b40dce61499e
-- title:
--   First Cohomology Rank Over Field
-- statement:
--   Definitions and structural lemmas for First Cohomology Rank Over Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyRankOverField.lean

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open scoped CategoryTheory.Obj
set_option autoImplicit false
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.AbelianFirstCohomologyOverField
end GlobalTheory.CompanionTheory.AbelianFirstCohomologyOverField


