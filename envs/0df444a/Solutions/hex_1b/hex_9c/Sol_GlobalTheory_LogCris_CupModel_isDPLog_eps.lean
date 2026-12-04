-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.isDPLog_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:00.03387+00:00
-- url     : https://prove2.me/submissions/094e032b-b2ad-4355-b721-198fc36547c2

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration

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
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution : IsDPLog Ex.δJ (1 + DualNumber.eps) DualNumber.eps := by
  have hm : (DualNumber.eps : Ex.D) ∈ Ex.J := Ideal.subset_span rfl
  rw [IsDPLog, add_sub_cancel_left]
  refine ⟨hm, 2, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 := Ex.δJ.factorial_mul_dpow_eq_pow (n := m + 2) hm
    have h2 : (DualNumber.eps : Ex.D) ^ (m + 2) = 0 := by
      rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
    have h3 : IsUnit (((m + 2).factorial : ℕ) : Ex.D) := by
      have := (IsUnit.mk0 (((m + 2).factorial : ℕ) : ℚ) (by exact_mod_cast Nat.factorial_ne_zero _)).map
        (algebraMap ℚ Ex.D)
      simpa using this
    rw [h2] at h1
    rw [(h3.mul_right_eq_zero).1 h1, mul_zero]
  · simp [Ex.δJ.dpow_one hm]
end GlobalTheory.LogCris.CupModel
