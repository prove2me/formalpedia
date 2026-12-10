-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.offT_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:44.548421+00:00
-- url     : https://prove2.me/submissions/9b649320-a433-43cc-bf84-f53e6f0b99b1

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {ι : Type*} {n : ℕ} (T : Set ι)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (M : ι × Fin n →₀ ℕ) (h : ∀ v ∈ M.support, v.1 ∉ T) : offT T M = M :=
  (Finsupp.filter_eq_self_iff _ _).2 fun v hv => h v (Finsupp.mem_support_iff.2 hv)
end Formalism.MainNotions.Proposition5Numerics
