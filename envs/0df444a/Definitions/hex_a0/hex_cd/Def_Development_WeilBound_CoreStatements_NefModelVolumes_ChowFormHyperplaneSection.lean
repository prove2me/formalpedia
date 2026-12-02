-- Prove2me | Definitions.hex_a0.hex_cd.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormHyperplaneSection
-- name    : Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormHyperplaneSection
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:59.204435+00:00
-- url     : https://prove2.me/theorems/a0cd252b-a390-5c3c-8a38-e68355a8b92d
-- title:
--   Chow Form Hyperplane Section
-- statement:
--   Definitions and structural lemmas for Chow Form Hyperplane Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/ChowFormHyperplaneSection.lean

import Definitions.hex_fe.hex_2c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormOfIntegralVersion
import Definitions.hex_85.hex_be.Def_Development_WeilBound_CoreStatements_NefModelVolumes_HyperplaneSectionDivCycle
import Definitions.hex_fb.hex_56.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormUniqueUpToConstant
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
namespace ChowFormCompatibility
attribute [local instance] MvPolynomial.gradedAlgebra
end ChowFormCompatibility


