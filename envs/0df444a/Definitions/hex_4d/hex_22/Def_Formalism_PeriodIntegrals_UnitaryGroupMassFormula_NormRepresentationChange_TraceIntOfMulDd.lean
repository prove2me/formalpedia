-- Prove2me | Definitions.hex_4d.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_TraceIntOfMulDd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_TraceIntOfMulDd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:01:50.309462+00:00
-- url     : https://prove2.me/theorems/4d22160f-5ca8-53b1-b2f0-3e877f17de11
-- title:
--   Trace Int Of Mul Dd
-- statement:
--   Definitions and structural lemmas for Trace Int Of Mul Dd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/TraceIntOfMulDd.lean

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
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
namespace PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.NRCW


