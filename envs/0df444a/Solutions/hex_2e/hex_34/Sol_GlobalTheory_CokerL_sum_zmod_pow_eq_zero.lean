-- Prove2me | solution 1 for GlobalTheory.CokerL.sum_zmod_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:10.930048+00:00
-- url     : https://prove2.me/submissions/252b889c-dced-4bd4-a5c0-aa7cfadbd6e1

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqId
import Theorems.hex_55.hex_f6.Thm_GlobalTheory_CokerL_sum_zmod_val_eq_sum_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL
namespace GlobalTheory.CokerL
theorem _root_.solution {K : Type} [Field K] (e : ℕ) [NeZero e] {r : K} (hr : r ^ e = 1)
    (h1 : r ≠ 1) : ∑ c : ZMod e, r ^ c.val = 0 := by
  rw [sum_zmod_val_eq_sum_range e (fun i => r ^ i), geom_sum_eq h1, hr, sub_self, zero_div]
end GlobalTheory.CokerL
