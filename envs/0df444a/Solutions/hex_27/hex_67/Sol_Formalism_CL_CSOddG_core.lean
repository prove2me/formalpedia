-- Prove2me | solution 1 for Formalism.CL.CSOddG.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:22.609868+00:00
-- url     : https://prove2.me/submissions/a7bd5450-5c5d-4db3-908a-c866f3750cda

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Theorems.hex_36.hex_16.Thm_Formalism_CL_CSOddG_Z_pow_top
import Theorems.hex_2b.hex_9a.Thm_Formalism_CL_CSOddG_Z_pow_lt
import Theorems.hex_20.hex_d4.Thm_Formalism_CL_CSOddG_norm_pinv_pow
import Theorems.hex_11.hex_32.Thm_Formalism_CL_CSOddG_one_lt_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSOddG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSOddG
theorem _root_.solution (g : ℕ) (hK : K p g) (r : ℕ) (s : Finset ℕ) (hr : r ∈ s) (a : ℕ → ℚ_[p])
    (ha : ∀ n, r < n → ‖a n‖ * ‖((n.choose r : ℕ) : ℚ_[p])‖ ≤ ‖a r‖) (har : a r ≠ 0) :
    ‖∑ n ∈ s, ((U p g - 1) ^ n).coeff (p ^ g * r) * a n‖ = (p : ℝ) ^ (r : ℤ) * ‖a r‖ := by
  rw [← Finset.add_sum_erase s _ hr]
  have hmain : ‖((U p g - 1) ^ r).coeff (p ^ g * r) * a r‖ = (p : ℝ) ^ (r : ℤ) * ‖a r‖ := by
    rw [Z_pow_top, norm_mul, norm_pinv_pow]
  have har' : 0 < ‖a r‖ := norm_pos_iff.mpr har
  have hrest : ‖∑ n ∈ s.erase r, ((U p g - 1) ^ n).coeff (p ^ g * r) * a n‖ ≤
      (p : ℝ) ^ ((r : ℤ) - 1) * ‖a r‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro n hn
    have hnr : n ≠ r := Finset.ne_of_mem_erase hn
    rw [norm_mul]
    rcases lt_or_gt_of_ne hnr with hlt | hgt
    · rw [Z_pow_lt g r n hlt, norm_zero, zero_mul]; positivity
    · calc ‖((U p g - 1) ^ n).coeff (p ^ g * r)‖ * ‖a n‖
          ≤ (p : ℝ) ^ ((r : ℤ) - 1) * ‖((n.choose r : ℕ) : ℚ_[p])‖ * ‖a n‖ := by
            gcongr; exact hK r n hgt
        _ = (p : ℝ) ^ ((r : ℤ) - 1) * (‖a n‖ * ‖((n.choose r : ℕ) : ℚ_[p])‖) := by ring
        _ ≤ (p : ℝ) ^ ((r : ℤ) - 1) * ‖a r‖ := by gcongr; exact ha n hgt
  have hlt : (p : ℝ) ^ ((r : ℤ) - 1) * ‖a r‖ < (p : ℝ) ^ (r : ℤ) * ‖a r‖ := by
    gcongr
    · exact one_lt_p
    · omega
  have hne : ‖((U p g - 1) ^ r).coeff (p ^ g * r) * a r‖ ≠
      ‖∑ n ∈ s.erase r, ((U p g - 1) ^ n).coeff (p ^ g * r) * a n‖ := by
    rw [hmain]; exact (lt_of_le_of_lt hrest hlt).ne'
  rw [Padic.add_eq_max_of_ne hne, hmain]
  exact max_eq_left (hrest.trans hlt.le)
end Formalism.CL.CSOddG
