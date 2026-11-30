-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.gauge_superconn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:40:10.862405+00:00
-- url     : https://prove2.me/submissions/436d92e9-c859-458f-9f1b-ba1f578e0a61

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_f6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompatStatement
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompatStatement
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompatStatement
import Definitions.hex_2b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreementStatement
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_0d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframeStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_89.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEq
import Theorems.hex_f8.hex_7b.Thm_GlobalTheory_T_dbar_adjoint_gauge_reframe_compat
import Theorems.hex_96.hex_1c.Thm_GlobalTheory_T_dbar_gauge_reframe_compat
import Theorems.hex_7a.hex_d2.Thm_GlobalTheory_T_nabla_gauge_reframe_compat
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g))
    (hτ : IsPeriodMap B τ) (hτ' : IsPeriodMap B (fun b => moeb γ (τ b)))
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    (hs : DifferentiableOn ℝ s (cov B g)) (P : Pt E g) (hP : P ∈ cov B g) :
    superconn τ (fun Q => h (reframe τ γ Q)) β u (gauge n τ γ s) P =
      frameAt n τ γ P.1 (superconn (fun b => moeb γ (τ b)) h β u s (reframe τ γ P)) := by
  simp only [superconn, map_add, map_smul]
  rw [GlobalTheory.T.nabla_gauge_reframe_compat B τ γ h β s hτ hτ' hh hpos hs P hP, GlobalTheory.T.dbar_gauge_reframe_compat B τ γ s hτ hτ' hs P hP,
    GlobalTheory.T.dbar_adjoint_gauge_reframe_compat B τ γ h s hτ hτ' hh hpos hs P hP]
end GlobalTheory.TorsionForm.Gauge
