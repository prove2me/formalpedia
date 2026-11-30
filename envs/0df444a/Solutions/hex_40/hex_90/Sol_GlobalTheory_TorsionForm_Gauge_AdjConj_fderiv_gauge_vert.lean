-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.AdjConj.fderiv_gauge_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:19.544205+00:00
-- url     : https://prove2.me/submissions/88e058bb-3068-4865-8a3d-bc90ece6843b

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat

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
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.AdjConj
theorem _root_.solution (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g)
    (s : Pt E g → Ext (n + n + g)) (P : Pt E g)
    (hA : DifferentiableAt ℝ (fun b => frameAt n τ γ b) P.1)
    (hu : DifferentiableAt ℝ (fun Q => s (reframe τ γ Q)) P) (w : Fin g → ℂ) :
    fderiv ℝ (gauge n τ γ s) P ((0 : E), w) =
      frameAt n τ γ P.1 (fderiv ℝ (fun Q => s (reframe τ γ Q)) P (0, w)) := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ (Ext (n + n + g)) (Ext (n + n + g)) ℝ ℝ
  have hc : HasFDerivAt (fun Q : Pt E g => L (frameAt n τ γ Q.1))
      (L.comp ((fderiv ℝ (fun b => frameAt n τ γ b) P.1).comp (ContinuousLinearMap.fst ℝ E (Fin g → ℂ)))) P :=
    L.hasFDerivAt.comp P (hA.hasFDerivAt.comp P (hasFDerivAt_fst))
  have h2 := hc.clm_apply hu.hasFDerivAt
  have e : gauge n τ γ s = fun Q => (L (frameAt n τ γ Q.1)) (s (reframe τ γ Q)) := rfl
  rw [e, h2.fderiv]
  simp [L]
end GlobalTheory.TorsionForm.Gauge.AdjConj
