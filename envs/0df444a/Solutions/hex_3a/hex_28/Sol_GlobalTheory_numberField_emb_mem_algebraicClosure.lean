-- Prove2me | solution 1 for GlobalTheory.numberField_emb_mem_algebraicClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:32:22.701814+00:00
-- url     : https://prove2.me/submissions/c0643013-dbf8-4454-9451-fc6228ea2788

import Mathlib
import Definitions.hex_4d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumberFieldEmbMemAlgebraicClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IntermediateField
namespace GlobalTheory
theorem _root_.solution {LL : Type} [Field LL] [NumberField LL]
    (e : LL →+* ℂ) (z : LL) : e z ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  have hz : IsAlgebraic ℚ z := Algebra.IsAlgebraic.isAlgebraic z
  simpa using hz.algHom e.toRatAlgHom
end GlobalTheory
