-- Prove2me | Definitions.hex_e3.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveFormNonvanishing
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveFormNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:07:48.516418+00:00
-- url     : https://prove2.me/theorems/e3010f0b-246e-5601-8b3c-fcc276380219
-- title:
--   PCurve Form Nonvanishing
-- statement:
--   Definitions and structural lemmas for PCurve Form Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveFormNonvanishing.lean

import Mathlib
import Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
import Definitions.hex_61.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveDegree
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace CurveFormNonvanishing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end CurveFormNonvanishing
end
end GroundTheory.Heights₂.Heights.Targets


