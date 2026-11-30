-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.cd_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:53.371508+00:00
-- url     : https://prove2.me/submissions/c443129c-1a3b-4814-83d8-b40a1b83013e

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
import Theorems.hex_8e.hex_e1.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_cd_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : Type} [Fintype n] [DecidableEq n]
    {k : WithTop ℕ∞} (f : E → Matrix n n ℂ) (hf : ∀ i j, ContDiff ℝ k (fun x => f x i j)) (i j : n) (x : E)
    (hx : (f x).det ≠ 0) : ContDiffAt ℝ k (fun x => (f x)⁻¹ i j) x := by
  have hdet : ContDiff ℝ k (fun x => (f x).det) := cd_det f hf
  have hadj : ContDiff ℝ k (fun x => (f x).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply cd_det (fun x => (f x).updateRow j (Pi.single i 1))
    intro a b
    by_cases h : a = j <;> simp [Matrix.updateRow_apply, h, contDiff_const, hf]
  have hinv : ContDiffAt ℝ k (fun x => ((f x).det)⁻¹) x := hdet.contDiffAt.inv hx
  have heq : (fun x => (f x)⁻¹ i j) = fun x => ((f x).det)⁻¹ * (f x).adjugate i j := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [heq]
  exact hinv.mul hadj.contDiffAt
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
