-- Prove2me | Definitions.hex_06.hex_5a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SnapperHyperplane
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_SnapperHyperplane
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:48:33.205136+00:00
-- url     : https://prove2.me/theorems/065ae415-625e-528d-818f-1c427c212149
-- title:
--   Snapper Hyperplane
-- statement:
--   Definitions and structural lemmas for Snapper Hyperplane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SnapperHyperplane.lean

import Mathlib
import Definitions.hex_22.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMixedTwistShift
import Definitions.hex_28.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplane
import Definitions.hex_6c.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotDevissageX
import Definitions.hex_ed.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplaneMid
import Definitions.hex_82.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperSectionX
import Definitions.hex_5a.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDiffPoly
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrLenEuler
import Definitions.hex_bf.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSubsetDiffConst
import Definitions.hex_62.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumEventual
import Definitions.hex_2f.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterSumTopVanish
import Definitions.hex_41.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.HtPt.Kra
open GroundTheory.Heights₂.Heights.Kleiman
universe u w
end PositivityTheory.HtPt.Kra


