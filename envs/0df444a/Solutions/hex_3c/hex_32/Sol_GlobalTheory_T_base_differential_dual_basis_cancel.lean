-- Prove2me | solution 1 for GlobalTheory.T.base_differential_dual_basis_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:14.020182+00:00
-- url     : https://prove2.me/submissions/d36a39c7-fc49-47df-a11b-b41272694f43

import Mathlib
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancelStatement
import Theorems.hex_4d.hex_9c.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d_sq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)), ContDiff ℝ 2 ψ → ∑ i, (dBase β (fun b' => d10 ψ b' (β i)) b (wedge (dt g i) w) + dBase β (fun b' => d01 ψ b' (β i)) b (wedge (dtb g i) w)) = 0 := by
  first | exact @GlobalTheory.TorsionForm.Fibrewise.SqZero.d_sq_zero | exact GlobalTheory.TorsionForm.Fibrewise.SqZero.d_sq_zero | (intros; apply GlobalTheory.TorsionForm.Fibrewise.SqZero.d_sq_zero <;> assumption)
end _root_.GlobalTheory.T
