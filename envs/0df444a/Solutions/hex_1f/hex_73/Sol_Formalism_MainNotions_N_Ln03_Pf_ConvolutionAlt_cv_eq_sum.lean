-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:11.775184+00:00
-- url     : https://prove2.me/submissions/cf844134-4543-4061-ab9a-fa1dd61d433e

import Mathlib
import Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm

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
theorem _root_.solution (f : PowerSeries R) (g : ℤ → M) (m : ℤ) (hg : ∀ k < m, g k = 0) (k : ℤ) (N : ℕ)
    (hN : k - m < N) : cv f g k = ∑ j ∈ Finset.range N, coeff j f • g (k - j) := by
  unfold cv
  apply finsum_eq_sum_of_support_subset
  intro j hj
  rw [Function.mem_support] at hj
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hjN
  exact hj (by rw [hg _ (by omega), smul_zero])
end Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
