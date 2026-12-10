-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.onT_add_offT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:03.675427+00:00
-- url     : https://prove2.me/submissions/9ea00b92-5a20-49b4-9d12-5aa85c5236fd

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
theorem _root_.solution (mo : ι × Fin n →₀ ℕ) : onT T mo + offT T mo = mo :=
  Finsupp.filter_add_filter_not mo _
end Formalism.MainNotions.Proposition5Numerics
