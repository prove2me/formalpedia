-- Prove2me | Definitions.hex_37.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Stage1OfUnipotentIntegralIsGroup
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Stage1OfUnipotentIntegralIsGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:16.425133+00:00
-- url     : https://prove2.me/theorems/37da755c-3962-5b96-9a67-39a5f2f7f58a
-- title:
--   Stage1 Of Unipotent Integral Is Group
-- statement:
--   Definitions and structural lemmas for Stage1 Of Unipotent Integral Is Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/Stage1OfUnipotentIntegralIsGroup.lean

import Mathlib
import Definitions.hex_71.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HTIntLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.CntFormula


