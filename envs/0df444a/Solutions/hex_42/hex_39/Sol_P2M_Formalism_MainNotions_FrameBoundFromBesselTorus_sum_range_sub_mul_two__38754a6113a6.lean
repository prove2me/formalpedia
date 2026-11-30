-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two__38754a6113a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:14.121274+00:00
-- url     : https://prove2.me/submissions/f467e50d-bcd7-44fd-908e-0948b3a68ebf

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_83.hex_b9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (r : ℕ) : ∑ a ∈ range r, (r - a) * 2 = r * (r + 1) := by
  have := sum_range_sub_mul_two r
  rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, add_zero] at this
  exact this
end Formalism.MainNotions.FrameBoundFromBesselTorus
