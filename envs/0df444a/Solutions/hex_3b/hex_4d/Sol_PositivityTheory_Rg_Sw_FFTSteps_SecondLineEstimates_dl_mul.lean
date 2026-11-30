-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.dl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:46.515141+00:00
-- url     : https://prove2.me/submissions/5d4035b2-f0be-473b-8a3b-ab5e2ea07273

import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
import Definitions.hex_ba.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLine
import Theorems.hex_e1.hex_62.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_kb_nonneg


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
namespace PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
theorem _root_.solution {c : ℝ} (hc : 0 < c) (t : ℝ) (b : Matrix (Fin n) (Fin n) ℂ) : |t| * dl c t b * kb b ≤ c / 4 := by
  have hk := kb_nonneg b
  have hA : 0 ≤ |t| * kb b := by positivity
  have h1 : |t| * dl c t b * kb b = c / 4 * (|t| * kb b / (|t| * kb b + 1)) := by
    unfold dl; field_simp
  rw [h1]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
end PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
