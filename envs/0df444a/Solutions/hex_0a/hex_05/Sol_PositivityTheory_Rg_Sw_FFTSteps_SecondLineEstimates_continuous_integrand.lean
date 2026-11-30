-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.continuous_integrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:38.115749+00:00
-- url     : https://prove2.me/submissions/bf032e91-c8d1-4e48-b8d2-f2eebaad367a

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
import Theorems.hex_8c.hex_62.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_continuous_evX
import Theorems.hex_35.hex_16.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_continuous_sq
import Theorems.hex_ad.hex_47.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_continuous_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
open PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}
variable (ε : Fin m → Bool) (c t : ℝ) (P : PX m n) (b : Matrix (Fin n) (Fin n) ℂ)
namespace PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
theorem _root_.solution (k : ℕ) (z : ℂ) :
    Continuous (fun x : Fin m → Fin n → ℂ => hk ε c t P b k x * Complex.exp (Complex.I * t * z * (b * gramX ε x).trace)) := by
  unfold hk gs
  have h1 := continuous_evX P
  have h2 := continuous_trace ε b
  have h3 : Continuous (fun x : Fin m → Fin n → ℂ => ∑ a, ∑ i, ‖x a i‖ ^ 2) := continuous_sq
  fun_prop
end PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
