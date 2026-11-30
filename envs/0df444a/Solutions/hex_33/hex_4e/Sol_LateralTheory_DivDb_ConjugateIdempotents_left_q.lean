-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.left_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:33.842148+00:00
-- url     : https://prove2.me/submissions/1fe449c1-693d-42b1-9241-f9d3a0219436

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
theorem _root_.solution {P Q α : Mat C N} (hQ : IsIdempotentElem Q) (h : Q * α * P = α) : Q * α = α := by
  rw [← h, ← mul_assoc, ← mul_assoc, hQ.eq]
end LateralTheory.DivDb.ConjugateIdempotents
