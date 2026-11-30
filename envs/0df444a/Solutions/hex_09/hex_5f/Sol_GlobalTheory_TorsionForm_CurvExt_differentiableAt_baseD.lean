-- Prove2me | solution 1 for GlobalTheory.TorsionForm.CurvExt.differentiableAt_baseD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:21.075436+00:00
-- url     : https://prove2.me/submissions/55d4ccf8-158a-44ef-8adc-8f17bb6e66ac

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
import Theorems.hex_7b.hex_85.Thm_GlobalTheory_TorsionForm_CurvExt_baseD_eq
import Theorems.hex_e7.hex_0b.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_wedge
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_d10
import Theorems.hex_64.hex_0b.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_d01
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.CurvExt
theorem _root_.solution (β : Fin n → E) {φ : E → ℂ} {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hφ : ContDiffAt ℝ 2 φ P.1) (hσ : DifferentiableAt ℝ σ P) :
    DifferentiableAt ℝ (fun Q => baseD β φ Q.1 (σ Q)) P := by
  simp only [baseD_eq]
  refine DifferentiableAt.fun_sum fun i _ => ?_
  exact ((differentiableAt_d10 hφ (β i)).comp P differentiableAt_fst).smul
      (differentiableAt_wedge _ hσ) |>.add
    (((differentiableAt_d01 hφ (β i)).comp P differentiableAt_fst).smul (differentiableAt_wedge _ hσ))
end GlobalTheory.TorsionForm.CurvExt
