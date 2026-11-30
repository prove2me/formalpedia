-- Prove2me | Definitions.hex_ed.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_RightInvHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_RightInvHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:45.768062+00:00
-- url     : https://prove2.me/theorems/ed4f3f76-685d-50ca-ad60-9fd58050d7d4
-- title:
--   Right Inv Holds
-- statement:
--   Definitions and structural lemmas for Right Inv Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/RightInvHolds.lean

import Mathlib
import Definitions.hex_c3.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_SkewSolve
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
namespace PI.TermsAtPtFiniteW
open Formalism.MainNotions.S Matrix
end PI.TermsAtPtFiniteW


