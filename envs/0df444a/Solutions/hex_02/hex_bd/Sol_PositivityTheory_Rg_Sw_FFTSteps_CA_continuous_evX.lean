-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.continuous_evX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:53.525059+00:00
-- url     : https://prove2.me/submissions/2a486dff-0232-48ac-ac57-0ac50b980809

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq
import Theorems.hex_cf.hex_06.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_continuous_pt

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
theorem _root_.solution (P : PX m n) : Continuous (evX P) := by
  induction P using MvPolynomial.induction_on
  next c =>
    have : evX (C c : PX m n) = fun _ => c := by funext x; simp [evX_eq]
    rw [this]; exact continuous_const
  next p q hp hq =>
    have : evX (p + q) = fun x => evX p x + evX q x := by funext x; simp [evX_eq]
    rw [this]; exact hp.add hq
  next p k hp =>
    have : evX (p * X k) = fun x => evX p x * pt x k := by funext x; simp [evX_eq]
    rw [this]; exact hp.mul (continuous_pt k)
end PositivityTheory.Rg.Sw.FFTSteps.CA
