-- Prove2me | Definitions.hex_8a.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeFieldOfField
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeFieldOfField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:54:26.209382+00:00
-- url     : https://prove2.me/theorems/8abb995a-9e11-5ec2-8d60-f0a42144121d
-- title:
--   Wedge Field Of Field
-- statement:
--   Definitions and structural lemmas for Wedge Field Of Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WedgeFieldOfField.lean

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
open GlobalTheory.CompanionTheory.Hodge.WedgeField
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo
end GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo


