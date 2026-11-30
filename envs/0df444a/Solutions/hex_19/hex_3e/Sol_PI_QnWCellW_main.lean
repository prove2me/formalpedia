-- Prove2me | solution 1 for PI.QnWCellW.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:52:33.033511+00:00
-- url     : https://prove2.me/submissions/29f743e9-31a0-485c-b6cf-9888089ee537

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_21.hex_ae.Thm_PI_QnWCellW_swp_val
import Theorems.hex_f2.hex_13.Thm_PI_QnWCellW_cf_one
import Theorems.hex_b1.hex_1d.Thm_PI_QnWCellW_wCell_last
import Theorems.hex_d5.hex_ac.Thm_PI_QnWCellW_Wm_mul_apply
import Theorems.hex_7f.hex_5e.Thm_PI_QnWCellW_mul_Wm_apply
import Theorems.hex_b9.hex_f9.Thm_PI_QnWCellW_bigCell_apply
import Theorems.hex_c2.hex_11.Thm_PI_QnWCellW_cN_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val

set_option autoImplicit false
open Matrix Finset
open PI PI.QnWCellW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
set_option maxHeartbeats 1000000
namespace PI.QnWCellW
theorem _root_.solution (k r : ℕ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    bigCell k r c μ =
      wCell k r (Fin.last r) c * bigCell k r (fun _ => 1) μ * wCell k r (Fin.last r) (fun _ => 1) := by
  rw [wCell_last, wCell_last]
  ext p q
  rw [mul_Wm_apply, Wm_mul_apply, cf_one, mul_one, bigCell_apply, bigCell_apply]
  have hp := p.isLt
  have hq := q.isLt
  simp only [cf, cN_one, swp_val]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega) | (congr 1 <;> congr 1 <;> congr 1 <;> omega) | (simp only [star_one, inv_one, mul_one, one_mul, mul_zero, zero_mul, star_zero, _root_.inv_zero] <;> first | rfl | (congr 1 <;> omega) | (congr 1 <;> congr 1 <;> congr 1 <;> omega))
end PI.QnWCellW
