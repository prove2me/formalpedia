-- Prove2me | Definitions.hex_f5.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowUnitCondition
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowUnitCondition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:01:03.755637+00:00
-- url     : https://prove2.me/theorems/f57602c7-842a-5d88-9289-2b6179901ab3
-- title:
--   Row Unit Condition
-- statement:
--   Definitions and structural lemmas for Row Unit Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowUnitCondition.lean

import Mathlib
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Definitions.hex_cb.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowLatticeMassHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowZUnitPf
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowZUnitPf


