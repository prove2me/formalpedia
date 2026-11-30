-- Prove2me | Definitions.hex_e8.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotDensVanish
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotDensVanish
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T13:42:38.325934+00:00
-- url     : https://prove2.me/theorems/e823e5a8-de7b-4b21-b43a-be09e2dfc115
-- title:
--   PProj Pot Dens Vanish
-- statement:
--   Definitions and structural lemmas for PProj Pot Dens Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjPotDensVanish.lean

import Mathlib
import Definitions.hex_dc.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjPotDensVanish
import Definitions.hex_e1.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjRegular
import Definitions.hex_6e.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjRankDropDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_ba.hex_f9.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_MaDensCompEqZeroOfRankLt
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology
end GroundTheory.Heights₂.Heights.Targets


