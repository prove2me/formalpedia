-- Prove2me | Definitions.hex_a4.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartLatticeFinitelyGenerated
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartLatticeFinitelyGenerated
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:50:49.784071+00:00
-- url     : https://prove2.me/theorems/a413372f-bd85-5079-ad5c-f6a31aa55908
-- title:
--   Chart Lattice Finitely Generated
-- statement:
--   Definitions and structural lemmas for Chart Lattice Finitely Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ChartLatticeFinitelyGenerated.lean

import Mathlib
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)


