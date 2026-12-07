-- Prove2me | solution 1 for GlobalTheory.T.integral_ddc_closed_form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:52:54.671206+00:00
-- url     : https://prove2.me/submissions/7e74bf83-31d2-454d-9505-be430b423436

import Mathlib
import Definitions.hex_9d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDdcClosedFormZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDdcClosedFormZeroStatement
import Theorems.hex_43.hex_62.Thm_GlobalTheory_CxFormStokes_integral_ddc_mul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (η Z : A.Fld), A.IsForm η → A.IsForm Z → A.del Z = 0 →
    A.dbar Z = 0 → A.integral (A.ddc η * Z) = 0 := by
  first | exact @GlobalTheory.CxFormStokes.integral_ddc_mul_eq_zero | exact GlobalTheory.CxFormStokes.integral_ddc_mul_eq_zero | (intros; apply GlobalTheory.CxFormStokes.integral_ddc_mul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
