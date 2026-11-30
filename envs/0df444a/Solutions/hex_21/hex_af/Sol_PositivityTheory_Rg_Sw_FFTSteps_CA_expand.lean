-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:50:13.784052+00:00
-- url     : https://prove2.me/submissions/a7a71c37-8b4c-4624-8abf-c1a08f3be4db

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg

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
theorem _root_.solution (Q : PX m n) (d : ℕ) (h : Q.support ⊆ D m n d) : Q = ∑ s ∈ D m n d, monomial s (coeff s Q) := by
  conv_lhs => rw [Q.as_sum]
  refine Finset.sum_subset h fun s _ hs => ?_
  rw [notMem_support_iff.1 hs, monomial_zero]
end PositivityTheory.Rg.Sw.FFTSteps.CA
