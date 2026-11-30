-- Prove2me | solution 1 for LevelStatements.Ln03.not_dvd_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:54.104286+00:00
-- url     : https://prove2.me/submissions/3a7277ab-16f2-46dd-8d28-f726d13a61f5

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace LevelStatements.Ln03
theorem _root_.solution (b : ℕ) (hb : ¬ l ∣ b) : ¬ (l : ℤ_[l]) ∣ (b : ℤ_[l]) := by
  intro h
  apply hb
  obtain ⟨c, hc⟩ := h
  have h2 := congrArg (PadicInt.toZMod : ℤ_[l] →+* ZMod l) hc
  simp only [map_natCast, map_mul, CharP.cast_eq_zero, ZMod.natCast_self, zero_mul] at h2
  exact (CharP.cast_eq_zero_iff (ZMod l) l b).1 h2
end LevelStatements.Ln03
