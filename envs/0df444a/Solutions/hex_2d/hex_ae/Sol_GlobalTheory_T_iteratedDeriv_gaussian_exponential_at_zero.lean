-- Prove2me | solution 1 for GlobalTheory.T.iteratedDeriv_gaussian_exponential_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:59:53.06674+00:00
-- url     : https://prove2.me/submissions/1eef99ff-b682-4b8c-bb60-138f970e2310

import Mathlib
import Definitions.hex_2b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivGaussianExponentialAtZero
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_3b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivGaussianExponentialAtZeroStatement
import Theorems.hex_02.hex_8e.Thm_GlobalTheory_CompanionTheory_DilFam_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (m n : ℕ) (X : Fin n → ℝ) (v : Fin m → Fin n → ℂ), Differentiable ℂ (fun z : ℂ => (Complex.exp ((m : ℂ) * z * ∑ j, (X j : ℂ)) * Complex.exp (-(2 * Real.pi : ℂ) * ∑ a, ∑ j, Complex.exp (2 * z * X j) * ((‖v a j‖ ^ 2 : ℝ) : ℂ)))) ∧ ∀ r : ℕ, iteratedDeriv r (fun z : ℂ => (Complex.exp ((m : ℂ) * z * ∑ j, (X j : ℂ)) * Complex.exp (-(2 * Real.pi : ℂ) * ∑ a, ∑ j, Complex.exp (2 * z * X j) * ((‖v a j‖ ^ 2 : ℝ) : ℂ)))) 0 = PositivityTheory.Rg.Sw.evX ((PositivityTheory.Rg.Sw.dil (m := m) (2 * Real.pi) X ^ r) 1) v * PositivityTheory.Rg.Sw.gs (2 * Real.pi) v := by
  first | exact @GlobalTheory.CompanionTheory.DilFam.main | exact GlobalTheory.CompanionTheory.DilFam.main | (intros; apply GlobalTheory.CompanionTheory.DilFam.main <;> assumption)
end _root_.GlobalTheory.T
