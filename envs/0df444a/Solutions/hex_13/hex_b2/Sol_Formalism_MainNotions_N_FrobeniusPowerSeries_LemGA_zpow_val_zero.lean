-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.zpow_val_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:22:01.076295+00:00
-- url     : https://prove2.me/submissions/93bd6f5e-da82-4f23-9067-aa0222ec1022

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution {x : LL} (hx : v x = 0) (hne : x ≠ 0) (z : ℤ) : v (x ^ z) = 0 := by
  have hn : ∀ n : ℕ, v (x ^ n) = 0 := fun n => by rw [AddValuation.map_pow, hx, smul_zero]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast]; exact hn n
  · rw [zpow_neg, zpow_natCast]
    have h1 : v ((x ^ n)⁻¹ * x ^ n) = 0 := by
      rw [inv_mul_cancel₀ (pow_ne_zero n hne), AddValuation.map_one]
    rwa [AddValuation.map_mul, hn n, add_zero] at h1
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
