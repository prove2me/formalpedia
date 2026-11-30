-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.nablaE_fsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:13.056514+00:00
-- url     : https://prove2.me/submissions/f3b36a33-74c7-4360-bca5-a1c14fabb5b9

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_dc.hex_2a.Thm_GlobalTheory_TorsionForm_Leibniz_connForm_smul
import Theorems.hex_58.hex_95.Thm_GlobalTheory_TorsionForm_Leibniz_nab10_base_smul_eq_add_of_differentiableAt
import Theorems.hex_fe.hex_3b.Thm_GlobalTheory_TorsionForm_Leibniz_d01_base_smul_section_eq_add
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul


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
    nablaE τ h β (fun Q => ψ Q.1 • r Q) P = ψ P.1 • nablaE τ h β r P + dBase β ψ P.1 (r P) := by
  simp only [nablaE, dBase, nab10_base_smul_eq_add_of_differentiableAt h hψ hr, d01_base_smul_section_eq_add hψ hr, connForm_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hor, wedge_add, wedge_smul, smul_add]
  abel
end GlobalTheory.TorsionForm.Leibniz
