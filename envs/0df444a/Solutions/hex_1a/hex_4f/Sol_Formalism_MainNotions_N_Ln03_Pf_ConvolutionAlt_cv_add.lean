-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:25.484492+00:00
-- url     : https://prove2.me/submissions/0e2f1b0f-29ac-40a4-8c89-d7f3ea776e37

import Mathlib
import Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
import Theorems.hex_1f.hex_73.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
open PowerSeries
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
namespace Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
theorem _root_.solution (f : PowerSeries R) (g g' : ℤ → M) (m : ℤ) (hg : ∀ k < m, g k = 0)
    (hg' : ∀ k < m, g' k = 0) (k : ℤ) : cv f (g + g') k = cv f g k + cv f g' k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (k - m)
  have hs : ∀ j < m, (g + g') j = 0 := fun j hj => by
    rw [Pi.add_apply, hg j hj, hg' j hj, add_zero]
  rw [cv_eq_sum f (g + g') m hs k N hN, cv_eq_sum f g m hg k N hN,
    cv_eq_sum f g' m hg' k N hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, smul_add]
end Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
