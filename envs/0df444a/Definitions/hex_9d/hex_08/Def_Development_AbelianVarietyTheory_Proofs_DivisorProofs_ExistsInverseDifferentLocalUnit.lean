-- Prove2me | Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:31.815146+00:00
-- url     : https://prove2.me/theorems/9d083b2d-f5df-5468-942d-21d99b4fe0d1
-- title:
--   Exists Inverse Different Local Unit
-- statement:
--   Definitions and structural lemmas for Exists Inverse Different Local Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.ImagDifferent
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ImagDifferent


