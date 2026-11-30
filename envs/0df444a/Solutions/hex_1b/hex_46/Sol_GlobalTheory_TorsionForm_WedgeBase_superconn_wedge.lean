-- Prove2me | solution 1 for GlobalTheory.TorsionForm.WedgeBase.superconn_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:28.979282+00:00
-- url     : https://prove2.me/submissions/0676c7f4-dc5e-4d9c-a7d9-7cdfd6494841

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_68.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommute
import Theorems.hex_e2.hex_1c.Thm_GlobalTheory_TorsionForm_WedgeBase_wedge_sum
import Theorems.hex_93.hex_7a.Thm_GlobalTheory_TorsionForm_WedgeBase_wedge_neg
import Theorems.hex_38.hex_f1.Thm_GlobalTheory_TorsionForm_WedgeBase_wedge_sub
import Theorems.hex_96.hex_4a.Thm_GlobalTheory_TorsionForm_WedgeBase_connForm_wedge
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_95.hex_7c.Thm_GlobalTheory_TorsionForm_Pullback_wedge_anticomm
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul
import Theorems.hex_69.hex_28.Thm_GlobalTheory_TorsionForm_contr_wedge_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.WedgeBase
variable {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.WedgeBase
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (k : Fin (n + n + g)) (r : Pt E g → Ext (n + n + g)) (P : Pt E g) (hk : ∀ a, k ≠ dzb n a)
    (hr : DifferentiableAt ℝ r P) :
    superconn τ h β u (fun Q => wedge k (r Q)) P = -wedge k (superconn τ h β u r P) := by
  have hL : HasFDerivAt (fun Q => wedge k (r Q))
      ((LinearMap.toContinuousLinearMap (wedgeLin k)).restrictScalars ℝ |>.comp (fderiv ℝ r P)) P :=
    ((LinearMap.toContinuousLinearMap (wedgeLin k)).restrictScalars ℝ).hasFDerivAt.comp P
      hr.hasFDerivAt
  have hfd : ∀ v, fderiv ℝ (fun Q => wedge k (r Q)) P v = wedge k (fderiv ℝ r P v) := fun v => by
    rw [hL.fderiv]; rfl
  have hd10 : ∀ v, d10 (fun Q => wedge k (r Q)) P v = wedge k (d10 r P v) := fun v => by
    rw [d10, d10, hfd, hfd, GlobalTheory.TorsionForm.Pullback.wedge_smul, wedge_sub,
      GlobalTheory.TorsionForm.Pullback.wedge_smul]
  have hd01 : ∀ v, d01 (fun Q => wedge k (r Q)) P v = wedge k (d01 r P v) := fun v => by
    rw [d01, d01, hfd, hfd, GlobalTheory.TorsionForm.Pullback.wedge_smul, GlobalTheory.TorsionForm.Pullback.wedge_add,
      GlobalTheory.TorsionForm.Pullback.wedge_smul]
  have hnab : ∀ v, pointDifference h (fun Q => wedge k (r Q)) P v = wedge k (pointDifference h r P v) := fun v => by
    rw [pointDifference, pointDifference, hd10, GlobalTheory.TorsionForm.Pullback.wedge_add, GlobalTheory.TorsionForm.Pullback.wedge_smul]
  have hN : nablaE τ h β (fun Q => wedge k (r Q)) P = -wedge k (nablaE τ h β r P) := by
    rw [nablaE, nablaE, wedge_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnab, hd01, connForm_wedge τ _ _ k hk, ← GlobalTheory.TorsionForm.Pullback.wedge_add,
      GlobalTheory.TorsionForm.Pullback.wedge_anticomm (dt g i) k,
      GlobalTheory.TorsionForm.Pullback.wedge_anticomm (dtb g i) k, ← neg_add, ← GlobalTheory.TorsionForm.Pullback.wedge_add]
  have hV : dbarV (fun Q => wedge k (r Q)) P = -wedge k (dbarV r P) := by
    rw [dbarV, dbarV, wedge_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hd01, GlobalTheory.TorsionForm.Pullback.wedge_anticomm (dzb n a) k]
  have hA : dbarAdj τ h (fun Q => wedge k (r Q)) P = -wedge k (dbarAdj τ h r P) := by
    rw [dbarAdj, dbarAdj, wedge_neg, wedge_sum, neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [wedge_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hnab, contr_wedge_of_ne (hk c).symm, GlobalTheory.TorsionForm.Pullback.wedge_smul, smul_neg, neg_neg]
  rw [superconn, superconn, hN, hV, hA, GlobalTheory.TorsionForm.Pullback.wedge_add,
    GlobalTheory.TorsionForm.Pullback.wedge_smul, GlobalTheory.TorsionForm.Pullback.wedge_add, ← neg_add, smul_neg, neg_add]
end GlobalTheory.TorsionForm.WedgeBase
