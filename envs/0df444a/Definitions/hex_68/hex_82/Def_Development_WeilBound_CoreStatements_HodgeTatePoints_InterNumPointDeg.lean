-- Prove2me | Definitions.hex_68.hex_82.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InterNumPointDeg
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_InterNumPointDeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:14.567394+00:00
-- url     : https://prove2.me/theorems/68825b05-e1a3-57a2-b687-690d0df29cc4
-- title:
--   Inter Num Point Deg
-- statement:
--   Definitions and structural lemmas for Inter Num Point Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/InterNumPointDeg.lean

import Mathlib
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_c1.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFilt
import Definitions.hex_e7.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFiltStep
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_d2.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeVanish
import Definitions.hex_19.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFiniteSections
import Definitions.hex_9f.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeTail
import Definitions.hex_83.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCutRestrLenExact
import Definitions.hex_2f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumCut
import Definitions.hex_56.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumPointDeg
import Definitions.hex_2a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumRestrict
import Definitions.hex_77.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrLenRestrict
import Definitions.hex_c1.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictQuotX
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


