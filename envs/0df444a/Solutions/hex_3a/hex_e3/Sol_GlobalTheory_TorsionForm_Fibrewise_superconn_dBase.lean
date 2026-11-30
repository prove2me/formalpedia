-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.superconn_dBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:01.977952+00:00
-- url     : https://prove2.me/submissions/835de9fc-610b-4113-9387-63d5f2183639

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
import Theorems.hex_ff.hex_4a.Thm_GlobalTheory_TorsionForm_Fibrewise_L2
import Theorems.hex_46.hex_f7.Thm_GlobalTheory_TorsionForm_Fibrewise_superconn_sum
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_TorsionForm_Fibrewise_differentiableAt_wedge
import Theorems.hex_d9.hex_2d.Thm_GlobalTheory_TorsionForm_Fibrewise_contDiff_d10
import Theorems.hex_ed.hex_16.Thm_GlobalTheory_TorsionForm_Fibrewise_contDiff_d01
import Theorems.hex_ed.hex_ac.Thm_GlobalTheory_TorsionForm_Fibrewise_differentiableAt_smul_base
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_TorsionForm_Fibrewise_dBase_apply
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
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
theorem _root_.solution {B : Set E} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
    (β : Fin n → E) (u : ℝ) (ψ : E → ℂ) (r : Pt E g → Ext (n + n + g)) (P : Pt E g)
    (hψ : ContDiff ℝ ∞ ψ) (hr : DifferentiableAt ℝ r P) :
    superconn τ h β u (fun Q => dBase β ψ Q.1 (r Q)) P =
      -dBase β ψ P.1 (superconn τ h β u r P) +
        ∑ i, (dBase β (fun b' => d10 ψ b' (β i)) P.1 (wedge (dt g i) (r P)) +
          dBase β (fun b' => d01 ψ b' (β i)) P.1 (wedge (dtb g i) (r P))) := by
  have c1 : ∀ j, DifferentiableAt ℝ (fun b => d10 ψ b (β j)) P.1 := fun j =>
    (contDiff_d10 ψ hψ (β j)).differentiable (by simp) _
  have c2 : ∀ j, DifferentiableAt ℝ (fun b => d01 ψ b (β j)) P.1 := fun j =>
    (contDiff_d01 ψ hψ (β j)).differentiable (by simp) _
  have w1 : ∀ j, DifferentiableAt ℝ (fun Q => wedge (dt g j) (r Q)) P := fun j =>
    differentiableAt_wedge _ hr
  have w2 : ∀ j, DifferentiableAt ℝ (fun Q => wedge (dtb g j) (r Q)) P := fun j =>
    differentiableAt_wedge _ hr
  have hdt : ∀ j a, dt g j ≠ dzb n a := fun j a e => by
    have := congrArg Fin.val e; simp [dt, dzb] at this; omega
  have hdtb : ∀ j a, dtb g j ≠ dzb n a := fun j a e => by
    have := congrArg Fin.val e; simp [dtb, dzb] at this; omega
  have e0 := superconn_sum τ h β u Finset.univ
    (fun j Q => d10 ψ Q.1 (β j) • wedge (dt g j) (r Q) + d01 ψ Q.1 (β j) • wedge (dtb g j) (r Q)) P
    (fun j _ => (differentiableAt_smul_base (c1 j) (w1 j)).add (differentiableAt_smul_base (c2 j) (w2 j)))
  rw [show (fun Q => dBase β ψ Q.1 (r Q)) = fun Q => ∑ j, (d10 ψ Q.1 (β j) • wedge (dt g j) (r Q) +
      d01 ψ Q.1 (β j) • wedge (dtb g j) (r Q)) from rfl, e0, dBase_apply β ψ P.1]
  have e1 : ∀ j, superconn τ h β u
      (fun Q => d10 ψ Q.1 (β j) • wedge (dt g j) (r Q) + d01 ψ Q.1 (β j) • wedge (dtb g j) (r Q)) P =
      (d10 ψ P.1 (β j) • -wedge (dt g j) (superconn τ h β u r P) +
        dBase β (fun b' => d10 ψ b' (β j)) P.1 (wedge (dt g j) (r P))) +
      (d01 ψ P.1 (β j) • -wedge (dtb g j) (superconn τ h β u r P) +
        dBase β (fun b' => d01 ψ b' (β j)) P.1 (wedge (dtb g j) (r P))) := by
    intro j
    have e := superconn_add τ h β u (differentiableAt_smul_base (c1 j) (w1 j))
      (differentiableAt_smul_base (c2 j) (w2 j))
    beta_reduce at e
    rw [e, L1 τ h β u _ _ P (c1 j) (w1 j), L1 τ h β u _ _ P (c2 j) (w2 j),
      L2 τ h β u _ r P (hdt j) hr, L2 τ h β u _ r P (hdtb j) hr]
  simp only [e1, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel
end GlobalTheory.TorsionForm.Fibrewise
