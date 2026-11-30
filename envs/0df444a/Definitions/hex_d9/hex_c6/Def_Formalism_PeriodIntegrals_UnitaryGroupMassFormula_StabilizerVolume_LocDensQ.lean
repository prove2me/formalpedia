-- Prove2me | Definitions.hex_d9.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensQ
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensQ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:27:23.748253+00:00
-- url     : https://prove2.me/theorems/d9c6e2c1-d39c-558c-bb1f-2ec0e805c500
-- title:
--   Loc Dens Q
-- statement:
--   Definitions and structural lemmas for Loc Dens Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean

import Mathlib
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open NumberField IsDedekindDomain Filter Asymptotics
open scoped nonZeroDivisors
namespace LocalCountingSum
variable (K : Type) [Field K] [NumberField K]
def cnt (n : ℕ) : ℝ := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
end LocalCountingSum
end PI.VolStabS


