-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.superconn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:56.52011+00:00
-- url     : https://prove2.me/submissions/000bd95b-d0c6-43e5-8744-9104cc6c607c

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_8d.hex_5c.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_d01_sum
import Theorems.hex_db.hex_b0.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_d01_comp_continuousLinearMap
import Theorems.hex_98.hex_38.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_hor_sum
import Theorems.hex_c7.hex_b0.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_nab10_sum
import Theorems.hex_73.hex_f3.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_nab10_comp
import Theorems.hex_dc.hex_4a.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92
import Theorems.hex_9a.hex_c2.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_sum__cda03fdd4408
import Theorems.hex_37.hex_51.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_connForm_sum
import Theorems.hex_9e.hex_e8.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_connForm_L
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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution {n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (a : Fin n → ℂ) (L : Ext (n + n + g) →L[ℂ] Ext (1 + 1 + g)) (ε : ℂ) (hε : ε * ε = 1)
    (hdt : ∀ i x, a i • wedge (dt g (0 : Fin 1)) (L x) = ε • L (wedge (dt g i) x))
    (hdtb : ∀ i x, star (a i) • wedge (dtb g (0 : Fin 1)) (L x) = ε • L (wedge (dtb g i) x))
    (hzw : ∀ c x, wedge (dzb 1 c) (L x) = ε • L (wedge (dzb n c) x))
    (hzc : ∀ c x, contr (dzb 1 c) (L x) = ε • L (contr (dzb n c) x))
    (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g) (hs : DifferentiableAt ℝ s P) :
    superconn τ h ![∑ i, a i • β i] u (fun Q => L (s Q)) P = ε • L (superconn τ h β u s P) := by
  have hnab : nablaE τ h ![∑ i, a i • β i] (fun Q => L (s Q)) P = ε • L (nablaE τ h β s P) := by
    unfold nablaE
    rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [nab10_comp h L s P _ hs, d01_comp_continuousLinearMap L s P _ hs, connForm_L τ P.1 _ L ε hε hzw hzc, hor_sum,
      nab10_sum, d01_sum, connForm_sum, ← map_add, ← Finset.sum_add_distrib]
    simp only [← smul_add]
    simp only [map_sum, map_smul]
    simp only [wedge_sum', wedge_smul', hdt, hdtb]
    simp only [map_sum, Finset.smul_sum, map_add, smul_add, Finset.sum_add_distrib]
  have hdbar : dbarV (fun Q => L (s Q)) P = ε • L (dbarV s P) := by
    unfold dbarV
    simp only [d01_comp_continuousLinearMap L s P _ hs, hzw, map_sum, Finset.smul_sum]
  have hadj : dbarAdj τ h (fun Q => L (s Q)) P = ε • L (dbarAdj τ h s P) := by
    unfold dbarAdj
    simp only [nab10_comp h L s P _ hs, hzc, map_neg, map_sum, map_smul, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [smul_comm]
  unfold superconn
  rw [hnab, hdbar, hadj, map_add, map_smul, map_add]
  module
end GlobalTheory.TorsionForm.OneVec.CurvPull
