-- Prove2me | solution 1 for GlobalTheory.CasimirOrder.form_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:15:30.371607+00:00
-- url     : https://prove2.me/submissions/79d816da-bc6c-4579-9fe3-b4ea0319f9a0

import Mathlib
import Definitions.hex_70.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntForm
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix
variable {O : Type} [Ring O]
namespace GlobalTheory.CasimirOrder
theorem _root_.solution (s : O →+ O) (φ : O →+ ℤ) (u v : O) : form s φ u v = φ (s u * v) := rfl
end GlobalTheory.CasimirOrder
