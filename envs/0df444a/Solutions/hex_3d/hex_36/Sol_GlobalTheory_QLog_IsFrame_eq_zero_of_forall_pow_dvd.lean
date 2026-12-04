-- Prove2me | solution 1 for GlobalTheory.QLog.IsFrame.eq_zero_of_forall_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:05:43.040272+00:00
-- url     : https://prove2.me/submissions/73ddae4c-5455-442c-b901-a0cdd23e1477

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable (p : ℕ) {B O : Type} (Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q]
variable {Q} {σ : Type} {d : ℕ}
variable {p} {θ : B →+* O}
namespace GlobalTheory.QLog
namespace IsFrame
theorem _root_.solution (h : IsFrame p Q θ) {x : B}
    (hx : ∀ n : ℕ, (p : B) ^ n ∣ x) : x = 0 :=
  IsHausdorff.haus h.complete.toIsHausdorff x fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, sub_zero]
    exact hx n
end IsFrame
end GlobalTheory.QLog
