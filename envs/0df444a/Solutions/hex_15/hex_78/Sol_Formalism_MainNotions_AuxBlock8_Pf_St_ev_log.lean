-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.ev_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:16.408104+00:00
-- url     : https://prove2.me/submissions/e9e6ff3f-6c85-4969-a5bf-480d866a359f

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (c α : ℝ) (hα : 0 < α) : ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ x ^ α := by
  have hε : (0 : ℝ) < 1 / (|c| + 1) := by positivity
  have h := (isLittleO_log_rpow_atTop hα).def hε
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxa] at hx
  have hc : |c| * (1 / (|c| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc c * Real.log x ≤ |c| * |Real.log x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |c| * (1 / (|c| + 1) * x ^ α) := by gcongr
    _ = (|c| * (1 / (|c| + 1))) * x ^ α := by ring
    _ ≤ 1 * x ^ α := by gcongr
    _ = x ^ α := one_mul _
end Formalism.MainNotions.AuxBlock8.Pf.St
