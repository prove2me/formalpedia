-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.dbarV_fsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:09.999998+00:00
-- url     : https://prove2.me/submissions/41c8d748-73c4-4ea7-9422-f4df30337be9

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_fe.hex_3b.Thm_GlobalTheory_TorsionForm_Leibniz_d01_base_smul_section_eq_add
import Theorems.hex_45.hex_07.Thm_GlobalTheory_TorsionForm_Leibniz_d01_zero_direction_eq_zero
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
    dbarV (fun Q => ψ Q.1 • r Q) P = ψ P.1 • dbarV r P := by
  simp only [dbarV, d01_base_smul_section_eq_add hψ hr, vert, d01_zero_direction_eq_zero, zero_smul, add_zero, wedge_smul,
    Finset.smul_sum]
end GlobalTheory.TorsionForm.Leibniz
