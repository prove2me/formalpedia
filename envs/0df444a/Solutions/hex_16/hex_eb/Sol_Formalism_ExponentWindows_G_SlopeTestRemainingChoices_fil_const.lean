-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fil_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:38:59.469064+00:00
-- url     : https://prove2.me/submissions/e72dfb54-02be-4c65-8c20-3ae1230856a1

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
theorem _root_.solution (Fil : ℤ → Submodule LL D) (k : ℕ) (a : ℤ)
    (h : ∀ u, a ≤ u → u < a + k → Fil u = Fil (u + 1)) : Fil a = Fil (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (fun u h1 h2 => h u h1 (by omega))]
    rw [h (a + k) (by omega) (by omega)]
    all_goals (congr 1; omega)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
