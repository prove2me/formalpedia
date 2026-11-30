-- Prove2me | Definitions.hex_74.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLeviLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLeviLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:11.168902+00:00
-- url     : https://prove2.me/theorems/744c872e-c65c-5285-b5ac-d128618c6d62
-- title:
--   PAPrime Chart Levi Local
-- statement:
--   Definitions and structural lemmas for PAPrime Chart Levi Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartLeviLocal.lean

import Mathlib
import Definitions.hex_7e.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
import Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
import Definitions.hex_66.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeLeviCharts
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp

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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp)
open scoped ContDiff
end GroundTheory.Heights₂.Heights.LowerBoundFree


