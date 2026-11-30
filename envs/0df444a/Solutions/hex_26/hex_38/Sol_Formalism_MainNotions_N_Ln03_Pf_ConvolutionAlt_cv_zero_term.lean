-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_zero_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:14.780574+00:00
-- url     : https://prove2.me/submissions/54147fd1-d13f-4879-8da0-4f4ce8bf2ddf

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
theorem _root_.solution (f : PowerSeries R) (g : ℤ → M) (hg : ∀ k < 0, g k = 0) :
    cv f g 0 = constantCoeff f • g 0 := by
  rw [cv_eq_sum f g 0 hg 0 1 (by omega), Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
end Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
