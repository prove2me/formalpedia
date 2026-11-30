-- Prove2me | solution 1 for Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:05:55.868797+00:00
-- url     : https://prove2.me/submissions/a0bd5b79-33d8-495c-bdf3-9e8bf417e9cd

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Theorems.hex_1e.hex_5f.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_norm_lt_one_iff_toZMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
theorem _root_.solution (c : ℤ_[l]) (hc : ‖c‖ = 1) : ∃ ω : ℤ_[l], ω ^ (l - 1) = 1 ∧ ‖ω - c‖ < 1 := by

  classical
  set F : Polynomial ℤ := Polynomial.X ^ (l - 1) - 1 with hFdef
  have hc0 : PadicInt.toZMod c ≠ 0 := fun h0 => by
    have := (norm_lt_one_iff_toZMod c).mpr h0
    rw [hc] at this
    exact lt_irrefl _ this
  have hn : ‖((l - 1 : ℕ) : ℤ_[l])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
    rw [norm_lt_one_iff_toZMod, map_natCast, ZMod.natCast_eq_zero_iff] at h
    have h2 := hl.out.two_le
    have := Nat.le_of_dvd (by omega) h
    omega
  have e1 : Polynomial.aeval c F = c ^ (l - 1) - 1 := by simp [hFdef]
  have e2 : Polynomial.aeval c (Polynomial.derivative F) = ((l - 1 : ℕ) : ℤ_[l]) * c ^ (l - 1 - 1) := by
    simp [hFdef, Polynomial.derivative_X_pow]
  have hF' : ‖Polynomial.aeval c (Polynomial.derivative F)‖ = 1 := by
    rw [e2, norm_mul, norm_pow, hc, one_pow, mul_one, hn]
  have hF : ‖Polynomial.aeval c F‖ < 1 := by
    rw [e1, norm_lt_one_iff_toZMod, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hc0, sub_self]
  obtain ⟨z, hz, hzc, -⟩ := hensels_lemma (F := F) (a := c) (by rw [hF', one_pow]; exact hF)
  refine ⟨z, ?_, ?_⟩
  · simpa [hFdef, sub_eq_zero] using hz
  · rw [hF'] at hzc; exact hzc
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
