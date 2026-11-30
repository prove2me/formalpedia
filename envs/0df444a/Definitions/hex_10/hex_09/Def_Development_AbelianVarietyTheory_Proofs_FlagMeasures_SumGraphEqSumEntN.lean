-- Prove2me | Definitions.hex_10.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumGraphEqSumEntN
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumGraphEqSumEntN
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:11:19.806126+00:00
-- url     : https://prove2.me/theorems/10098d34-fd5e-444c-bc0d-c9762275fb13
-- title:
--   Sum Graph Eq Sum Ent N
-- statement:
--   Definitions and structural lemmas for Sum Graph Eq Sum Ent N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumGraphEqSumEntN.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLm


