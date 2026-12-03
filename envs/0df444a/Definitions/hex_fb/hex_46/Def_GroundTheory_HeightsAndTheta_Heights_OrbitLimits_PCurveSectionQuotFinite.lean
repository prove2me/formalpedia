-- Prove2me | Definitions.hex_fb.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:06:36.899459+00:00
-- url     : https://prove2.me/theorems/fb46d6ab-0524-56a2-ba9a-78403314b4e9
-- title:
--   PCurve Section Quot Finite
-- statement:
--   Definitions and structural lemmas for PCurve Section Quot Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
namespace CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end CurveSectionQuotientFinite
end
end GroundTheory.Heights₂.Heights.Targets


