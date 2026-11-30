-- Prove2me | Definitions.hex_8d.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CommonMult
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CommonMult
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:47:15.445127+00:00
-- url     : https://prove2.me/theorems/8dcb4caa-0ea7-57c9-bd2b-6db8ca4f9e52
-- title:
--   Common Mult
-- statement:
--   Definitions and structural lemmas for Common Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CommonMult.lean

import Mathlib
import Definitions.hex_00.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichESymmApply
import Definitions.hex_0e.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalTheoryWindows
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


