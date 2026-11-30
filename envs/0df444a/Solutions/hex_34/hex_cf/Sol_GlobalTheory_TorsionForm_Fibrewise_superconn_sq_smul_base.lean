-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.superconn_sq_smul_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:57.261696+00:00
-- url     : https://prove2.me/submissions/a8c97b71-81fd-42e8-bb2c-965b0b5f6789

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibnizStatement
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommuteStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancelStatement
import Definitions.hex_08.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecompositionStatement
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreement
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_TorsionForm_Fibrewise_L1
import Theorems.hex_04.hex_fb.Thm_GlobalTheory_TorsionForm_Fibrewise_L3
import Theorems.hex_25.hex_be.Thm_GlobalTheory_TorsionForm_Fibrewise_isOpen_cov
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_TorsionForm_Fibrewise_differentiableAt_wedge
import Theorems.hex_d9.hex_2d.Thm_GlobalTheory_TorsionForm_Fibrewise_contDiff_d10
import Theorems.hex_ed.hex_16.Thm_GlobalTheory_TorsionForm_Fibrewise_contDiff_d01
import Theorems.hex_ed.hex_ac.Thm_GlobalTheory_TorsionForm_Fibrewise_differentiableAt_smul_base
import Theorems.hex_3a.hex_e3.Thm_GlobalTheory_TorsionForm_Fibrewise_superconn_dBase
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_FlatSmooth_isOpen_cov
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_contDiffOn_superconn_of_period
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_TorsionForm_Fibrewise_dBase_apply
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_isOpen_cov
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise
theorem _root_.solution {B : Set E} [FiniteDimensional ℂ E] (τ : E → Matrix (Fin g) (Fin g) ℂ)
    (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (ψ : E → ℂ) (r : Pt E g → Ext (n + n + g))
    (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    (hψ : ContDiff ℝ ∞ ψ) (hr : ContDiffOn ℝ ∞ r (cov B g)) {P : Pt E g} (hP : P ∈ cov B g) :
    superconn τ h β u (superconn τ h β u (fun Q => ψ Q.1 • r Q)) P =
      ψ P.1 • superconn τ h β u (superconn τ h β u r) P := by
  have hO : IsOpen (cov B g) := isOpen_cov hτ.1
  have dr : ∀ Q ∈ cov B g, DifferentiableAt ℝ r Q := fun Q hQ =>
    (hr.contDiffAt (hO.mem_nhds hQ)).differentiableAt (by simp)
  have hBr : ContDiffOn ℝ ∞ (superconn τ h β u r) (cov B g) := GlobalTheory.T.contDiffOn_superconn_of_period B τ h β u r hτ hh hpos hr
  have dBr : DifferentiableAt ℝ (superconn τ h β u r) P :=
    (hBr.contDiffAt (hO.mem_nhds hP)).differentiableAt (by simp)
  have dψ : ∀ b, DifferentiableAt ℝ ψ b := fun b => hψ.differentiable (by simp) b
  have e1 : superconn τ h β u (fun Q => ψ Q.1 • r Q) =ᶠ[𝓝 P]
      fun Q => ψ Q.1 • superconn τ h β u r Q + dBase β ψ Q.1 (r Q) := by
    filter_upwards [hO.mem_nhds hP] with Q hQ
    exact L1 τ h β u ψ r Q (dψ _) (dr Q hQ)
  have dD : DifferentiableAt ℝ (fun Q => dBase β ψ Q.1 (r Q)) P := by
    simp only [dBase_apply]
    exact DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_smul_base (((contDiff_d10 ψ hψ (β j)).differentiable (by simp)) _)
        (differentiableAt_wedge (dt g j) (dr P hP))).add
      (differentiableAt_smul_base (((contDiff_d01 ψ hψ (β j)).differentiable (by simp)) _)
        (differentiableAt_wedge (dtb g j) (dr P hP)))
  have e2 := superconn_add τ h β u (differentiableAt_smul_base (dψ P.1) dBr) dD
  beta_reduce at e2
  rw [superconn_congr τ h β u e1, e2, L1 τ h β u ψ _ P (dψ _) dBr,
    superconn_dBase (B := B) τ h β u ψ r P hψ (dr P hP), L3 β ψ P.1 (r P) (hψ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))]
  abel
end GlobalTheory.TorsionForm.Fibrewise
