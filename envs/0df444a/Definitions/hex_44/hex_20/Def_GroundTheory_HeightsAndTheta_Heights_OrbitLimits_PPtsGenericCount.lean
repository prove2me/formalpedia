-- Prove2me | Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsGenericCount
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsGenericCount
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:39:42.396052+00:00
-- url     : https://prove2.me/theorems/44202a1b-6a66-5a07-b3ef-07354dd652b9
-- title:
--   PPts Generic Count
-- statement:
--   Definitions and structural lemmas for PPts Generic Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsGenericCount.lean

import Mathlib
import Definitions.hex_01.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsGenericCount
import Definitions.hex_31.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StGoodChartModel
import Definitions.hex_c7.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StComponentsGenericCount
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSheetLift
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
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
open MeasureTheory Filter Topology Matrix ComplexSets
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsGoodProj mcPts segre fibre IsSheet)
namespace PtsGenericCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e m : ℕ}
end PtsGenericCount
end GroundTheory.Heights₂.Heights


