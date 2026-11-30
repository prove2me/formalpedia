-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.dbarAdj_fsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:43.7058+00:00
-- url     : https://prove2.me/submissions/d82f84d1-9bb1-45b1-9ac5-b28b96ea0f0a

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_TorsionForm_Leibniz_contr_smul
import Theorems.hex_58.hex_95.Thm_GlobalTheory_TorsionForm_Leibniz_nab10_base_smul_eq_add_of_differentiableAt
import Theorems.hex_e6.hex_56.Thm_GlobalTheory_TorsionForm_Leibniz_d10_apply_zero_vector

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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
  GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
  {ψ : E → ℂ} {r : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution (hψ : DifferentiableAt ℝ ψ P.1) (hr : DifferentiableAt ℝ r P) :
    dbarAdj τ h (fun Q => ψ Q.1 • r Q) P = ψ P.1 • dbarAdj τ h r P := by
  simp only [dbarAdj, nab10_base_smul_eq_add_of_differentiableAt h hψ hr, vert, d10_apply_zero_vector, zero_smul, add_zero, contr_smul,
    Finset.smul_sum, smul_neg, smul_comm (ψ P.1)]
end GlobalTheory.TorsionForm.Leibniz
