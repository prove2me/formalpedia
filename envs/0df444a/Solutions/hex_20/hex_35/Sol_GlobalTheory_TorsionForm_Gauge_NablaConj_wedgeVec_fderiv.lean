-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.wedgeVec_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:57:40.972349+00:00
-- url     : https://prove2.me/submissions/0a06cc1f-0a12-4747-92ac-4d47bca9d834

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul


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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor GlobalTheory.TorsionForm.FrameContr
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution (u : V → Fin m → ℂ) (x : V → Ext m) (b : V)
    (hu : ∀ k, DifferentiableAt ℝ (fun b' => u b' k) b) (hx : DifferentiableAt ℝ x b) :
    DifferentiableAt ℝ (fun b' => wedgeVec (u b') (x b')) b ∧ ∀ v,
      fderiv ℝ (fun b' => wedgeVec (u b') (x b')) b v =
        wedgeVec (fun k => fderiv ℝ (fun b' => u b' k) b v) (x b) + wedgeVec (u b) (fderiv ℝ x b v) := by
  let L : Fin m → Ext m →L[ℝ] Ext m := fun k =>
    (LinearMap.toContinuousLinearMap (wedgeLin k)).restrictScalars ℝ
  have hL : ∀ k w, L k w = wedge k w := fun k w => rfl
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hu k).hasFDerivAt.smul ((L k).hasFDerivAt.comp b hx.hasFDerivAt)
  have e : (fun b' => wedgeVec (u b') (x b')) = fun b' => ∑ k, u b' k • L k (x b') := by
    funext b'; rw [wedgeVec_apply]; rfl
  rw [e]
  refine ⟨h.differentiableAt, fun v => ?_⟩
  erw [h.fderiv]
  simp [wedgeVec_apply, ContinuousLinearMap.sum_apply, hL, Finset.sum_add_distrib, add_comm]
end GlobalTheory.TorsionForm.Gauge.NablaConj
