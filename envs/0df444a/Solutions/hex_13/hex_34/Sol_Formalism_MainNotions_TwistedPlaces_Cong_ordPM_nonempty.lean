-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.ordPM_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:35:00.775987+00:00
-- url     : https://prove2.me/submissions/47649cc2-96b1-470b-ae0a-3bded2476190

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong
namespace Formalism.MainNotions.TwistedPlaces.Cong
theorem _root_.solution (K l : ℕ) (hl : Odd l) :
    {o : ℕ | 0 < o ∧ ((l : ZMod (2 ^ K)) ^ o = 1 ∨ (l : ZMod (2 ^ K)) ^ o = -1)}.Nonempty := by
  have hc : Nat.Coprime l (2 ^ K) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_two_right.mpr hl
  refine ⟨Nat.totient (2 ^ K), Nat.totient_pos.mpr (by positivity), Or.inl ?_⟩
  have h1 := Nat.ModEq.pow_totient hc
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  push_cast at h2
  exact h2
end Formalism.MainNotions.TwistedPlaces.Cong
