-- Prove2me | Definitions.hex_03.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAndFinrankLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAndFinrankLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:42:55.753497+00:00
-- url     : https://prove2.me/theorems/035e33b9-abb6-5d77-b9de-fd3e81c6c37f
-- title:
--   Finite And Finrank Le
-- statement:
--   Definitions and structural lemmas for Finite And Finrank Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAndFinrankLe.lean

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeOfBijective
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
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds
end GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds


