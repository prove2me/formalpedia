-- Prove2me | Definitions.hex_d5.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXHU
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXHU
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:48:35.062537+00:00
-- url     : https://prove2.me/theorems/d5da1632-2f35-5a60-9494-3e0b485298a2
-- title:
--   Nc Real XHU
-- statement:
--   Definitions and structural lemmas for Nc Real XHU, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXHU.lean

import Mathlib
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped ENNReal
namespace Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.NcReal.JX


