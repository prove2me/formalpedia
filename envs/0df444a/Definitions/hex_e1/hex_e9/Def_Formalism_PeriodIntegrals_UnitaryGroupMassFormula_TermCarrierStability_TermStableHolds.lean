-- Prove2me | Definitions.hex_e1.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_TermStableHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_TermStableHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:44:09.457969+00:00
-- url     : https://prove2.me/theorems/e1e9f5b2-0886-4c5a-bb80-65eaa1a31a61
-- title:
--   Term Stable Holds
-- statement:
--   Definitions and structural lemmas for Term Stable Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/TermStableHolds.lean

import Mathlib
import Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.TCS


