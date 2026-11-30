-- Prove2me | solution 1 for GlobalTheory.AlgebraicIntegerMultiple.isAlgebraic_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:42.972702+00:00
-- url     : https://prove2.me/submissions/33d93758-e9bf-4d76-a6ab-5e11c0d7faa6

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraicIntegerMultiple
open NumberField
namespace GlobalTheory.AlgebraicIntegerMultiple
theorem _root_.solution {E : Type} [Field E] [NumberField E] (c : E) : IsAlgebraic ℤ c := by
  have h : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 h.isAlgebraic
end GlobalTheory.AlgebraicIntegerMultiple
