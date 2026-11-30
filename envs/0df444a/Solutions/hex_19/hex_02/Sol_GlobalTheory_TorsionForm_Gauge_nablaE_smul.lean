-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.nablaE_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:35.605668+00:00
-- url     : https://prove2.me/submissions/961ecee2-087e-408d-a9d9-0d099e3cbdbc

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Theorems.hex_87.hex_10.Thm_GlobalTheory_TorsionForm_Gauge_d01_smul
import Theorems.hex_89.hex_7d.Thm_GlobalTheory_TorsionForm_Gauge_connection_smul
import Theorems.hex_09.hex_c3.Thm_GlobalTheory_TorsionForm_Gauge_connForm_smul
import Theorems.hex_6e.hex_1f.Thm_GlobalTheory_TorsionForm_Gauge_wedge_add
import Theorems.hex_c3.hex_b1.Thm_GlobalTheory_TorsionForm_Gauge_wedge_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) :
    nablaE τ h β (fun Q => ρ Q • s Q) P = ρ P • nablaE τ h β s P +
      ∑ i, (d10 ρ P (hor τ P (β i)) • wedge (dt g i) (s P) +
        d01 ρ P (hor τ P (β i)) • wedge (dtb g i) (s P)) := by
  simp only [nablaE, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [connection_smul h hρ hs, d01_smul hρ hs, connForm_smul]
  simp only [wedge_add, wedge_smul]
  module
end GlobalTheory.TorsionForm.Gauge
