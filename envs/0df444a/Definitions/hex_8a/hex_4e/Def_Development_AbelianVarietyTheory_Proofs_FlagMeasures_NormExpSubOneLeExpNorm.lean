-- Prove2me | Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:52:51.410314+00:00
-- url     : https://prove2.me/theorems/8a4ef6d1-aad0-53dd-a502-ee97a0d84622
-- title:
--   Norm Exp Sub One Le Exp Norm
-- statement:
--   Definitions and structural lemmas for Norm Exp Sub One Le Exp Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
namespace GlobalTheory
namespace NearUnitaryExp
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}
end NearUnitaryExp
end GlobalTheory


