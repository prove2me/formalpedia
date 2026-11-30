-- Prove2me | Definitions.hex_bb.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TraceOneUnramified
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TraceOneUnramified
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:56:51.510478+00:00
-- url     : https://prove2.me/theorems/bb525e7e-d635-522c-8c39-e16bc42197c7
-- title:
--   Trace One Unramified
-- statement:
--   Definitions and structural lemmas for Trace One Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/TraceOneUnramified.lean

import Mathlib
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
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
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Dual
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Dual
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


