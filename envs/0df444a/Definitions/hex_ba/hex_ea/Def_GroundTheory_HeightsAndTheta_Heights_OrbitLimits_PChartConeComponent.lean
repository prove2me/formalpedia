-- Prove2me | Definitions.hex_ba.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartConeComponent
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartConeComponent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:07:39.016811+00:00
-- url     : https://prove2.me/theorems/baea7f03-f5f2-50b8-a68b-854eeed274db
-- title:
--   PChart Cone Component
-- statement:
--   Definitions and structural lemmas for PChart Cone Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartConeComponent.lean

import Mathlib
import Definitions.hex_e8.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeComponent
import Definitions.hex_ba.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDivisorComponents
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666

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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiProjPrime)
open GroundTheory.Heights₂.Heights (segreChartComponents mem_segreChartComponents)
end GroundTheory.Heights₂.Heights.Targets


