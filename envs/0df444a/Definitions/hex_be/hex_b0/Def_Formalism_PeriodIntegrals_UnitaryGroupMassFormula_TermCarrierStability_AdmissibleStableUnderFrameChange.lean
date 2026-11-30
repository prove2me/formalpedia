-- Prove2me | Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:08:44.755264+00:00
-- url     : https://prove2.me/theorems/beb09af4-8ad3-4cd3-a87f-0af669110afa
-- title:
--   Admissible Stable Under Frame Change
-- statement:
--   Definitions and structural lemmas for Admissible Stable Under Frame Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/AdmissibleStableUnderFrameChange.lean

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
end PI.TCS


