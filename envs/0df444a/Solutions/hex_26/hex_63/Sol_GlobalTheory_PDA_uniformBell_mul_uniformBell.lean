-- Prove2me | solution 1 for GlobalTheory.PDA.uniformBell_mul_uniformBell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:22:40.108138+00:00
-- url     : https://prove2.me/submissions/7b363889-8e1e-443b-887a-e50771d1bb84

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
theorem _root_.solution (m n k : ℕ) (hk : k ≠ 0) :
    m.uniformBell k * n.uniformBell k * (m * k + n * k).choose (m * k) = (m + n).choose m * (m + n).uniformBell k := by
  have q : ∀ a : ℕ, (a.uniformBell k : ℚ) = (a * k).factorial / ((k.factorial : ℚ) ^ a * a.factorial) := by
    intro a
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.uniformBell_mul_eq a hk)
  have : ((m.uniformBell k * n.uniformBell k * (m * k + n * k).choose (m * k) : ℕ) : ℚ) =
      (((m + n).choose m * (m + n).uniformBell k : ℕ) : ℚ) := by
    push_cast
    rw [q, q, q, Nat.cast_add_choose, Nat.cast_add_choose, add_mul, pow_add]
    field_simp
  exact_mod_cast this
end GlobalTheory.PDA
