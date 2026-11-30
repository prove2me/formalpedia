-- Prove2me | solution 1 for GlobalTheory.ExpChartExpanding.norm_mul_le_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:46:42.811068+00:00
-- url     : https://prove2.me/submissions/f9d87341-a11e-4ee1-8466-ff2b912bc45b

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [NormedAlgebra ℝ A] [CompleteSpace A]
namespace GlobalTheory.ExpChartExpanding
theorem _root_.solution {x y : A} {a : ℝ} (hx : ‖x - 1‖ ≤ a - 1) : ‖x * y‖ ≤ a * ‖y‖ := by
  have e : x * y = (x - 1) * y + y := by noncomm_ring
  rw [e]
  have := norm_add_le ((x - 1) * y) y
  have := norm_mul_le (x - 1) y
  nlinarith [norm_nonneg y]
end GlobalTheory.ExpChartExpanding
