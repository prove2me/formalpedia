-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.C_l_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:46:17.165467+00:00
-- url     : https://prove2.me/submissions/13d6f58c-1e56-45ee-b011-d6ee09821488

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_ea.hex_75.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_l_unit_mul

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
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {l : ℕ} (hl0 : (l : O) ≠ 0) {n k : ℕ}
    (hk : k ≤ (IsDiscreteValuationRing.addVal O (l : O)).toNat * n) :
    (C ϖ : O⟦X⟧) ^ k ∣ (C (l : O) : O⟦X⟧) ^ n := by
  obtain ⟨v, hv⟩ := l_unit_mul hϖ hl0
  have h : ϖ ^ k ∣ (l : O) ^ n := by
    rw [hv, mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow ϖ hk) _
  have h2 := map_dvd (C : O →+* O⟦X⟧) h
  rw [map_pow, map_pow] at h2
  exact h2
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
