-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.right_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:11.291726+00:00
-- url     : https://prove2.me/submissions/85c2a257-ca70-4d96-b710-a24d925e830c

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution {P Q α : Mat C N} (hP : IsIdempotentElem P) (h : Q * α * P = α) : α * P = α := by
  rw [← h, mul_assoc, hP.eq]
end LateralTheory.DivDb.ConjugateIdempotents
