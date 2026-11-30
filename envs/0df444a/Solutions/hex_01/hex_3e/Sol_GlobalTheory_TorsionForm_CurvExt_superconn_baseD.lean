-- Prove2me | solution 1 for GlobalTheory.TorsionForm.CurvExt.superconn_baseD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:57.695912+00:00
-- url     : https://prove2.me/submissions/881ae796-1ebd-4437-a6aa-54d1f8533fb6

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_TorsionForm_CurvExt_superconn_sum
import Theorems.hex_7b.hex_85.Thm_GlobalTheory_TorsionForm_CurvExt_baseD_eq
import Theorems.hex_e7.hex_0b.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_wedge
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_d10
import Theorems.hex_64.hex_0b.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_d01
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_77.hex_29.Thm_GlobalTheory_T_base_curvature_terms_sum_zero
import Theorems.hex_26.hex_4f.Thm_GlobalTheory_T_superconn_base_smul_leibniz
import Theorems.hex_a8.hex_33.Thm_GlobalTheory_T_superconn_wedge_anticomm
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.CurvExt
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    {φ : E → ℂ} {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hφ : ContDiffAt ℝ 2 φ P.1) (hσ : DifferentiableAt ℝ σ P) :
    superconn τ h β u (fun Q => baseD β φ Q.1 (σ Q)) P = -baseD β φ P.1 (superconn τ h β u σ P) := by
  have h10 : ∀ i, DifferentiableAt ℝ (fun Q : Pt E g => d10 φ Q.1 (β i)) P := fun i =>
    (differentiableAt_d10 hφ (β i)).comp P differentiableAt_fst
  have h01 : ∀ i, DifferentiableAt ℝ (fun Q : Pt E g => d01 φ Q.1 (β i)) P := fun i =>
    (differentiableAt_d01 hφ (β i)).comp P differentiableAt_fst
  have ef : (fun Q : Pt E g => baseD β φ Q.1 (σ Q)) = fun Q => ∑ i,
      (d10 φ Q.1 (β i) • wedge (dt g i) (σ Q) + d01 φ Q.1 (β i) • wedge (dtb g i) (σ Q)) := by
    funext Q; exact baseD_eq β φ Q.1 (σ Q)
  rw [ef, superconn_sum τ h β u _ (F := fun i Q => d10 φ Q.1 (β i) • wedge (dt g i) (σ Q) +
      d01 φ Q.1 (β i) • wedge (dtb g i) (σ Q)) fun i _ =>
    ((h10 i).smul (differentiableAt_wedge _ hσ)).add ((h01 i).smul (differentiableAt_wedge _ hσ))]
  have hterm : ∀ i, superconn τ h β u (fun Q => d10 φ Q.1 (β i) • wedge (dt g i) (σ Q) +
        d01 φ Q.1 (β i) • wedge (dtb g i) (σ Q)) P =
      (baseD β (fun b' => d10 φ b' (β i)) P.1 (wedge (dt g i) (σ P)) +
        baseD β (fun b' => d01 φ b' (β i)) P.1 (wedge (dtb g i) (σ P))) -
      (d10 φ P.1 (β i) • wedge (dt g i) (superconn τ h β u σ P) +
        d01 φ P.1 (β i) • wedge (dtb g i) (superconn τ h β u σ P)) := by
    intro i
    rw [superconn_add τ h β u (s₁ := fun Q => d10 φ Q.1 (β i) • wedge (dt g i) (σ Q))
      (s₂ := fun Q => d01 φ Q.1 (β i) • wedge (dtb g i) (σ Q)) ((h10 i).smul (differentiableAt_wedge _ hσ))
      ((h01 i).smul (differentiableAt_wedge _ hσ))]
    rw [GlobalTheory.T.superconn_base_smul_leibniz τ h β u (φ := fun b' => d10 φ b' (β i)) (σ := fun Q => wedge (dt g i) (σ Q))
        (differentiableAt_d10 hφ (β i)) (differentiableAt_wedge _ hσ),
      GlobalTheory.T.superconn_base_smul_leibniz τ h β u (φ := fun b' => d01 φ b' (β i)) (σ := fun Q => wedge (dtb g i) (σ Q))
        (differentiableAt_d01 hφ (β i)) (differentiableAt_wedge _ hσ)]
    rw [show dt g i = (i.castAdd n).castAdd g from rfl, show dtb g i = (i.natAdd n).castAdd g from rfl,
      GlobalTheory.T.superconn_wedge_anticomm τ h β u (i.castAdd n) hσ, GlobalTheory.T.superconn_wedge_anticomm τ h β u (i.natAdd n) hσ]
    simp only [smul_neg]
    abel
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, GlobalTheory.T.base_curvature_terms_sum_zero β hφ (σ P),
    zero_sub, baseD_eq]
end GlobalTheory.TorsionForm.CurvExt
