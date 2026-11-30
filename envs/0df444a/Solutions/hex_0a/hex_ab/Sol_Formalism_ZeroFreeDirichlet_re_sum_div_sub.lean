-- Prove2me | solution 1 for Formalism.ZeroFreeDirichlet.re_sum_div_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T11:44:56.004718+00:00
-- url     : https://prove2.me/submissions/7a4b4e6b-01fd-42f5-94e1-d0a4bfa151ba

import Definitions.hex_5e.hex_69.Def_Formalism_LandauZeroFreeBounds_NoZeroComplexOf
import Definitions.hex_67.hex_3a.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LocalZerosOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet
namespace Formalism.ZeroFreeDirichlet
theorem _root_.solution (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    (∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)).re = ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (z - ρ)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [div_eq_mul_one_div, show ((m ρ : ℕ) : ℂ) = ((m ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
end Formalism.ZeroFreeDirichlet
