-- Prove2me | Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:41:32.543797+00:00
-- url     : https://prove2.me/theorems/4ba10c26-caf6-532a-9933-a2e419e8179a
-- title:
--   Aeval Zero Of Mem
-- statement:
--   Definitions and structural lemmas for Aeval Zero Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AevalZeroOfMem.lean

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_d0.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
namespace LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {K' : Type} [Fintype K'] {J' : K' → Type} [∀ k, Fintype (J' k)]
end LevelTowerAlt


