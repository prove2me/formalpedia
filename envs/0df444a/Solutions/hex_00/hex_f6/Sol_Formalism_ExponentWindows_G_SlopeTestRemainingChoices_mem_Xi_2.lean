-- Prove2me | solution 2 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.mem_Xi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:21.043769+00:00
-- url     : https://prove2.me/submissions/495ce88d-ac9a-4b18-83a3-a71103efcd15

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
theorem solution {X : ℤ → Submodule LL D} {f : Amb LL Ks D} :
    f ∈ Xi Ks X ↔ ∀ i, cf f i ∈ (X i).baseChange Ks := by 
  exact Iff.rfl
