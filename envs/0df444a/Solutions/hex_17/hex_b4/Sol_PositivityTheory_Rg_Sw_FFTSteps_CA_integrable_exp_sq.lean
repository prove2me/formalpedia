-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_exp_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:55.078566+00:00
-- url     : https://prove2.me/submissions/c074ed2b-a164-4786-a405-759604338295

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_9a.hex_15.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_gauss_plane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin m → Fin n → ℂ => Real.exp (-(b * sq x))) := by
  have hin : Integrable (fun y : Fin n → ℂ => ∏ i, Real.exp (-(b * ‖y i‖ ^ 2))) := by
    have := Integrable.fintype_prod (ι := Fin n) (E := ℂ) (f := fun _ z => Real.exp (-(b * ‖z‖ ^ 2)))
      (μ := fun _ => (volume : Measure ℂ)) (fun _ => integrable_gauss_plane hb)
    exact this
  have hout : Integrable (fun x : Fin m → Fin n → ℂ => ∏ a, ∏ i, Real.exp (-(b * ‖x a i‖ ^ 2))) := by
    have := Integrable.fintype_prod (ι := Fin m) (E := Fin n → ℂ) (f := fun _ y => ∏ i, Real.exp (-(b * ‖y i‖ ^ 2)))
      (μ := fun _ => (volume : Measure (Fin n → ℂ))) (fun _ => hin)
    exact this
  refine hout.congr (Filter.Eventually.of_forall fun x => ?_)
  show ∏ a, ∏ i, Real.exp (-(b * ‖x a i‖ ^ 2)) = Real.exp (-(b * sq x))
  unfold sq
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
end PositivityTheory.Rg.Sw.FFTSteps.CA
