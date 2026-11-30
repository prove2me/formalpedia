-- Prove2me | Definitions.hex_1f.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_ContinuousInvSqrt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_ContinuousInvSqrt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:24:24.966138+00:00
-- url     : https://prove2.me/theorems/1fc797c6-2b40-4bc0-875f-1981854ac73c
-- title:
--   Continuous Inv Sqrt
-- statement:
--   Definitions and structural lemmas for Continuous Inv Sqrt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/ContinuousInvSqrt.lean

import Mathlib
import Definitions.hex_8b.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronTruncOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.EF.PK
open Complex MeasureTheory intervalIntegral Real
end PI.EF.PK


