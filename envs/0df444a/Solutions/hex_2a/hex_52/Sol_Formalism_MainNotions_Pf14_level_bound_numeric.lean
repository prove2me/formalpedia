-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.level_bound_numeric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:36:24.590898+00:00
-- url     : https://prove2.me/submissions/0a94d38b-caa3-4bea-b102-80419778e434

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (C Ct0 r N X c0 z : ℝ) (hC2 : 2 ≤ C) (hC3 : Ct0 ≤ C) (hr : 2 ≤ r) (hN : 0 ≤ N) (hX : 0 ≤ X)
    (hc0 : 0 ≤ c0) : Ct0 * N * X + N * c0 + (r * N * c0 + z) ≤ C * r * N * (X + c0) + z := by
  have hCr : Ct0 ≤ C * r := le_trans hC3 (le_mul_of_one_le_right (by linarith) (by linarith))
  have hCr2 : r + 1 ≤ C * r := by
    have : 2 * r ≤ C * r := mul_le_mul_of_nonneg_right hC2 (by linarith)
    linarith
  have e1 : Ct0 * N * X ≤ C * r * N * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr hN) hX
  have e2 : (r + 1) * (N * c0) ≤ C * r * (N * c0) := mul_le_mul_of_nonneg_right hCr2 (mul_nonneg hN hc0)
  have e3 : C * r * N * (X + c0) = C * r * N * X + C * r * (N * c0) := by ring
  have e4 : (r + 1) * (N * c0) = r * N * c0 + N * c0 := by ring
  rw [e3]
  linarith
end Formalism.MainNotions.Pf14
