-- Prove2me | Definitions.hex_48.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensQ
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensQ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:42.80646+00:00
-- url     : https://prove2.me/theorems/48ef294e-a0b1-5887-8e2a-bf0691221d91
-- title:
--   Loc Dens Q
-- statement:
--   Definitions and structural lemmas for Loc Dens Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensQ.lean

import Mathlib
import Definitions.hex_3c.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabSW
open NumberField IsDedekindDomain Filter Asymptotics
open scoped nonZeroDivisors
namespace LocalCountingSum
variable (K : Type) [Field K] [NumberField K]
def cnt (n : ℕ) : ℝ := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
end LocalCountingSum
end PI.VolStabSW


