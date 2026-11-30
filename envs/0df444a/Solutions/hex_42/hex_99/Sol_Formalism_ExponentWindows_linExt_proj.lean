-- Prove2me | solution 1 for Formalism.ExponentWindows.linExt_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:56:11.742411+00:00
-- url     : https://prove2.me/submissions/8c2b1a8a-3c7f-4d12-99b8-4777cc1e5b2c

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (u : Fin r → PowerSeries O) (j : Fin r) :
    linExt (LinearMap.proj j : (Fin r → O) →ₗ[O] O) u = u j := by
  rw [linExt_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_apply, Ne.symm hij]
  · intro h
    exact absurd (Finset.mem_univ j) h
end Formalism.ExponentWindows
