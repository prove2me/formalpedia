-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.secLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:12:09.543696+00:00
-- url     : https://prove2.me/submissions/9248876f-770c-4adb-ba07-81cc6ce195f1

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
import Theorems.hex_90.hex_a0.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_dl_pos
import Theorems.hex_13.hex_19.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_hasDerivAt_Fk
import Theorems.hex_7a.hex_5c.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_iter
import Theorems.hex_b5.hex_0c.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_evX_bound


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
open SecondLineEstimates
namespace PositivityTheory.Rg.Sw.FFTSteps
theorem _root_.solution : SecLine := by
  intro m n ε c t hc P b hb
  obtain ⟨Cp, hCp, D, hP⟩ := evX_bound P
  have hF : (fun z : ℂ => ∫ x : Fin m → Fin n → ℂ, evX P x * gs c x *
      Complex.exp (Complex.I * t * z * (b * gramX ε x).trace)) = Fk ε c t P b 0 := by
    funext z; simp [Fk, hk]
  refine ⟨dl c t b, dl_pos hc t b, ?_, ?_, ?_⟩
  · rw [hF]
    intro z hz
    exact (hasDerivAt_Fk ε c t P b hb hc Cp hCp D hP 0 z hz).differentiableAt.differentiableWithinAt
  · intro z _
    simp only [secN, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  · intro k
    rw [hF, iter ε c t P b hb hc Cp hCp D hP k 0 (by simpa using dl_pos hc t b)]
    simp only [Fk, hk, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← integral_const_mul]
    congr 1; funext x; rw [mul_pow]; ring
end PositivityTheory.Rg.Sw.FFTSteps
