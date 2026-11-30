-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.span_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:12:50.258505+00:00
-- url     : https://prove2.me/submissions/638b65be-4f05-446e-82c8-4d624098a555

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
theorem _root_.solution {p : ℕ} (hp : p.Prime) : (span {(p : ℤ)}).IsPrime := by
  exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
end Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
