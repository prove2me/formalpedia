-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.eval_PP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:41:29.914492+00:00
-- url     : https://prove2.me/submissions/cea99108-4610-4c10-94b1-8e26bd8ee919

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
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (u : LLˣ) (ℓ E : ℕ) (JS : Finset ℤ) :
    (PPoly u ℓ E JS).eval 1 =
      (∏ i ∈ JS.erase 0, (1 - ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) * ((ℓ ^ E : ℕ) : LL) := by
  first
    | simp [PPoly, Polynomial.eval_prod, Polynomial.eval_finset_sum]
    | simp [PPoly, Polynomial.eval_prod, Polynomial.eval_finset_sum, mul_comm]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
