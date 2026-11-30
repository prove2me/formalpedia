-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mom_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:02.685925+00:00
-- url     : https://prove2.me/submissions/27e785c3-5832-4874-a96b-94507059e24e

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq
import Theorems.hex_fa.hex_6e.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_evX_gs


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
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {c : ℝ} (hc : 0 < c) (p q : PX m n) : mom c (p - q) = mom c p - mom c q := by
  unfold mom
  have e : ∀ x, evX (p - q) x * gs c x = evX p x * gs c x - evX q x * gs c x := by
    intro x; simp only [evX_eq, map_sub, sub_mul]
  simp_rw [e]
  exact integral_sub (integrable_evX_gs hc p) (integrable_evX_gs hc q)
end PositivityTheory.Rg.Sw.FFTSteps.CA
