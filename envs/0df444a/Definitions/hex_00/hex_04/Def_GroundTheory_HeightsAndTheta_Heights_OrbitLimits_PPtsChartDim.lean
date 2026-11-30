-- Prove2me | Definitions.hex_00.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDim
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDim
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:34:46.466366+00:00
-- url     : https://prove2.me/theorems/00048a61-765a-54a4-aade-7b71b0fad53c
-- title:
--   PPts Chart Dim
-- statement:
--   Definitions and structural lemmas for PPts Chart Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDim.lean

import Mathlib
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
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
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar)
end GroundTheory.Heights₂.Heights


