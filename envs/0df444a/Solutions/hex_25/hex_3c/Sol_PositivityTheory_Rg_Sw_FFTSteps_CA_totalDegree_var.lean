-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.totalDegree_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:07:39.326409+00:00
-- url     : https://prove2.me/submissions/8da647ae-14db-45e2-addf-5e8f8f0150df

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_40.hex_06.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_false
import Theorems.hex_72.hex_72.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_true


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
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (k : Fin m × Fin n × Bool) :
    (subR u (X k : PX m n)).totalDegree ≤ 1 := by
  rcases k with ⟨a, i, _ | _⟩
  · rw [subR_X_false]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_C, totalDegree_X]
  · rw [subR_X_true]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_C, totalDegree_X]
end PositivityTheory.Rg.Sw.FFTSteps.CA
