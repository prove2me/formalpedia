-- Prove2me | Definitions.hex_1d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyDimensionLowerBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyDimensionLowerBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:21:56.20948+00:00
-- url     : https://prove2.me/theorems/1d5e5454-40c7-5eb2-9b71-2208b8a253e7
-- title:
--   First Cohomology Dimension Lower Bound
-- statement:
--   Definitions and structural lemmas for First Cohomology Dimension Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyDimensionLowerBound.lean

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_ef.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AbelianSchemeSpreadsOverLocalization
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitelyManySectionsPointsClosedStatement
import Definitions.hex_c1.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StalkIdealRepresentsClosedSubschemeStatement
import Definitions.hex_6f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusRepresentsTrivialityStatement
import Definitions.hex_d0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedFibreStructureCohomologyFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.FirstCohomologyLowerBound
end GlobalTheory.CompanionTheory.FirstCohomologyLowerBound


