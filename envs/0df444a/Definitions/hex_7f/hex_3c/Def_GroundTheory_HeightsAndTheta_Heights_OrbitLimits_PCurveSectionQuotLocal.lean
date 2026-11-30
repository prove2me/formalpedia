-- Prove2me | Definitions.hex_7f.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:38:54.911526+00:00
-- url     : https://prove2.me/theorems/7f3c6d42-5f51-577d-a07b-1685991807a9
-- title:
--   PCurve Section Quot Local
-- statement:
--   Definitions and structural lemmas for PCurve Section Quot Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotLocal.lean

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalAmple
noncomputable section
namespace CurveSectionQuotientLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  (y : (Σ k, ι k) → Ω)
end CurveSectionQuotientLocal
end
end GroundTheory.Heights₂.Heights.Targets


