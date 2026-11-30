-- Prove2me | solution 1 for GlobalTheory.LeviLogChain.levi_const_mul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:19.741552+00:00
-- url     : https://prove2.me/submissions/99b89d11-1685-4afc-9bc6-652d59e16df8

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}
namespace GlobalTheory.LeviLogChain
theorem _root_.solution {f : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (w : Fin e → ℂ) : levi (fun x => c * f x) z w = c * levi f z w := by
  have h1 : fderiv ℝ (fun x => c * f x) =ᶠ[𝓝 z] fun x => c • fderiv ℝ f x := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact fderiv_const_mul (hx.differentiableAt (by norm_num)) c
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold levi
  rw [h1.fderiv_eq, fderiv_fun_const_smul hf']
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
end GlobalTheory.LeviLogChain
