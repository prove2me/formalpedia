-- Prove2me | Definitions.hex_d9.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialModelPoint
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialModelPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:12:47.921836+00:00
-- url     : https://prove2.me/theorems/d98156d7-d8b7-59f9-be3d-90bd84f03961
-- title:
--   PSpecial Model Point
-- statement:
--   Definitions and structural lemmas for PSpecial Model Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialModelPoint.lean

import Mathlib
import Definitions.hex_da.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastBis
import Definitions.hex_11.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisSide
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


