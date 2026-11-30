-- Prove2me | Definitions.hex_12.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_MemIntegerRingIffNormLeOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_MemIntegerRingIffNormLeOne
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:58:11.502188+00:00
-- url     : https://prove2.me/theorems/12e6de94-5367-4da2-8ea7-91d7162911f1
-- title:
--   Mem Integer Ring Iff Norm Le One
-- statement:
--   Definitions and structural lemmas for Mem Integer Ring Iff Norm Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ConjugateNormBound/MemIntegerRingIffNormLeOne.lean

import Mathlib
import Definitions.hex_39.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
namespace PI.BeConjNormW
namespace InverseCommuting
variable {p : ℕ} [Fact p.Prime]
end InverseCommuting
end PI.BeConjNormW


