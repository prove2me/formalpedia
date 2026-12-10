-- Prove2me | Definitions.hex_1e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditiveStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditiveStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:52:46.755128+00:00
-- url     : https://prove2.me/theorems/1ecd775e-6834-5b2f-a29d-ba7478508e7f
-- title:
--   Primitive Torsor Class Additive Statement
-- statement:
--   Definitions and structural lemmas for Primitive Torsor Class Additive Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveTorsorClassAdditiveStatement.lean

import Mathlib
import Definitions.hex_f3.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditive
import Definitions.hex_cd.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullOWOverComp
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory


