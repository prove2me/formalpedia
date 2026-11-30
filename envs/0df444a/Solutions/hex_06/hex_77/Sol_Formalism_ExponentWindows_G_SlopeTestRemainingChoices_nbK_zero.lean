-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.nbK_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:44:48.844088+00:00
-- url     : https://prove2.me/submissions/9b944500-2e98-4769-8e75-318eda253140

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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (kind : Kind) (g b : ℤ) (hg : 0 ≤ g) (hb : kind ≠ Kind.thin → g < b)
    (U : Submodule LL D) : NbK kind b U (0 + g) = NbK kind b U 0 := by
  cases kind <;> simp only [NbK, NbThin, NbUp, NbDown] <;> (try split_ifs) <;>
    first | rfl | omega | (have := hb (by decide); omega)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
