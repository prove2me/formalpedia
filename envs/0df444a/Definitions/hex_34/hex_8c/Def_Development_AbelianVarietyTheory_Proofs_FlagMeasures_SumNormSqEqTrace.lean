-- Prove2me | Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:04:40.851022+00:00
-- url     : https://prove2.me/theorems/348c4484-90b6-5aae-bbe3-a789bb299888
-- title:
--   Sum Norm Sq Eq Trace
-- statement:
--   Definitions and structural lemmas for Sum Norm Sq Eq Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.FrobNorm
variable {k r : ℕ}
end GlobalTheory.ThA.FrobNorm


