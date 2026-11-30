-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_cancel_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:12.374227+00:00
-- url     : https://prove2.me/submissions/2923b486-8427-4d6e-a3bb-eb979b51e496

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_73.hex_ba.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_dvd_of_map_eq_zero
import Theorems.hex_44.hex_89.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_map_C_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {G : O⟦X⟧} (hG : IsDist G) (k : ℕ) :
    ∀ {x a : O⟦X⟧}, C ϖ ^ k * x = a * G → G ∣ x := by
  induction k with
  | zero =>
    intro x a h
    rw [pow_zero, one_mul] at h
    exact ⟨a, by rw [h, mul_comm]⟩
  | succ k ih =>
    intro x a h
    have hmapC := ContM_map_C_unif hϖ
    have hdvd : C ϖ ∣ a * G := ⟨C ϖ ^ k * x, by rw [← h]; ring⟩
    have hmap0 : (a * G).map (IsLocalRing.residue O) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, map_mul, hmapC, zero_mul]
    rw [map_mul] at hmap0
    rcases mul_eq_zero.1 hmap0 with ha0 | hG0
    · obtain ⟨a', rfl⟩ := ContM_dvd_of_map_eq_zero hϖ ha0
      apply ih (a := a')
      have hne : (C ϖ : O⟦X⟧) ≠ 0 := by
        intro h0
        apply hϖ.ne_zero
        have h1 := congrArg (coeff 0) h0
        simpa using h1
      apply mul_left_cancel₀ hne
      linear_combination h
    · exact absurd hG0 hG
end Formalism.MainNotions.N.FrobeniusPowerSeries
