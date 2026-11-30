-- Prove2me | Definitions.hex_12.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormSecIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormSecIntegrable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:02.71266+00:00
-- url     : https://prove2.me/theorems/120518b4-07ce-55a6-a8cb-bc1f467e29ed
-- title:
--   PLog Norm Sec Integrable
-- statement:
--   Definitions and structural lemmas for PLog Norm Sec Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormSecIntegrable.lean

import Mathlib
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Definitions.hex_07.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeN
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection MIntegrable logNormSec locDens
  locDensCont)
end GroundTheory.Heights₂.Heights.AnalyticLimit


