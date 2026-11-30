-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.fderiv_fsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:05:33.202121+00:00
-- url     : https://prove2.me/submissions/1e2314ac-5c02-4f29-a704-1c060831e54b

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz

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
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution {c : Pt E g → ℂ} {r : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hc : DifferentiableAt ℝ c P) (hr : DifferentiableAt ℝ r P) (w : Pt E g) :
    fderiv ℝ (fun Q => c Q • r Q) P w = c P • fderiv ℝ r P w + fderiv ℝ c P w • r P := by
  rw [fderiv_fun_smul hc hr]
  simp
end GlobalTheory.TorsionForm.Leibniz
