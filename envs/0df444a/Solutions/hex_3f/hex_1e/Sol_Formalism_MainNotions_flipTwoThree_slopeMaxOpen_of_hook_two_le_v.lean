-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.slopeMaxOpen_of_hook_two_le_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:13:51.79587+00:00
-- url     : https://prove2.me/submissions/e628b21d-896a-4601-a9c4-9240073b6a7f

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Theorems.hex_1b.hex_ec.Thm_Formalism_MainNotions_flipTwoThree_colAbsShifted_nonneg
import Theorems.hex_8a.hex_a2.Thm_Formalism_MainNotions_flipTwoThree_log_hookConst_le_sq_mul_log
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hH : HookBound) (D : D7) (hv : 2 ≤ D.host.v) (hR : SlopeMaxC D) : SlopeMaxOpenPart D 4 := by
  intro u hu
  refine (hR u hu).trans (Finset.sum_le_sum (fun τ _ => ?_))
  have hk : (0 : ℝ) < D.R.k := by exact_mod_cast columnCount_pos D
  have hv0 : (0 : ℝ) < D.host.v := by linarith
  have hlog : Real.log (4 * (D.R.k : ℝ) ^ 4 * D.host.v ^ 2) ≤ 4 * Real.log (D.R.k * D.host.v) := by
    rw [show (4 : ℝ) * Real.log (D.R.k * D.host.v) = Real.log (((D.R.k : ℝ) * D.host.v) ^ 4) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have h4 : (4 : ℝ) ≤ D.host.v ^ 2 := by nlinarith
    calc 4 * (D.R.k : ℝ) ^ 4 * D.host.v ^ 2 ≤ D.host.v ^ 2 * (D.R.k : ℝ) ^ 4 * D.host.v ^ 2 := by gcongr
      _ = ((D.R.k : ℝ) * D.host.v) ^ 4 := by ring
  have h1 := mul_le_mul_of_nonneg_left hlog (colAbsShifted_nonneg D u τ)
  have h2 := log_hookConst_le_sq_mul_log hH D u τ
  have hT : 0 ≤ Real.log (Tu D u) := Real.log_natCast_nonneg _
  have h3 : -(lamCol D u τ (D.R.k - 1) : ℝ) * Real.log (Tu D u) ≤
      |(lamCol D u τ (D.R.k - 1) : ℝ)| * Real.log (Tu D u) :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) hT
  nlinarith
end Formalism.MainNotions.flipTwoThree
