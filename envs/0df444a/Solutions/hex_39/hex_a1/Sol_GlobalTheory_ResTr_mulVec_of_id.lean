-- Prove2me | solution 1 for GlobalTheory.ResTr.mulVec_of_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:37.518053+00:00
-- url     : https://prove2.me/submissions/de8a384e-8cf8-46ce-bb91-fe0d795562ce

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_3f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetAverageEqHarishChandraRestricti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
open GlobalTheory GlobalTheory.ResTr
variable {g : ℕ} [Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
namespace GlobalTheory.ResTr
theorem _root_.solution {N : ℕ} (M : Mt g N) (x : Fin N → ZMod g) (i : Fin N)
    (h : ∀ j, x j ≠ 0 → M i j = if i = j then 1 else 0) : M.mulVec x i = x i := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · by_cases hx : x i = 0
    · rw [hx, mul_zero]
    · rw [h i hx, if_pos rfl, one_mul]
  · intro j _ hji
    by_cases hx : x j = 0
    · rw [hx, mul_zero]
    · rw [h j hx, if_neg (Ne.symm hji), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi
end GlobalTheory.ResTr
