-- Prove2me | Definitions.hex_cd.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittDecomposition_EnlargeStep
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittDecomposition_EnlargeStep
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T22:28:47.796582+00:00
-- url     : https://prove2.me/theorems/cd3929d7-876f-4f0c-8b30-74c4f5655ce6
-- title:
--   Enlarge Step
-- statement:
--   Definitions and structural lemmas for Enlarge Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WittDecomposition/EnlargeStep.lean

import Mathlib
import Definitions.hex_35.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittDecomposition_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.Witt
variable {K V : Type} [Field K] [StarRing K] [CharZero K] [AddCommGroup V] [Module K V]
end PI.Witt


