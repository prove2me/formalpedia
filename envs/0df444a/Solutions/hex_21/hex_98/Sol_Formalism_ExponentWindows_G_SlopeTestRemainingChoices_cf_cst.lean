-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:36:57.667919+00:00
-- url     : https://prove2.me/submissions/88d0f748-a3ae-4b2f-a9d1-b532815b68e6

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (d : D) (i : ℤ) :
    cf (cstD Ks d) i = if i = 0 then (1 : Ks) ⊗ₜ[LL] d else 0 := by
  by_cases h : i = 0
  · subst h
    simp [cf, cstD]
  · simp [cf, cstD, h]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
