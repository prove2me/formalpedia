-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.addVal_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:28.168797+00:00
-- url     : https://prove2.me/submissions/312af37e-c83e-4909-bd97-501ecae73efc

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_b7.hex_f2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_natCast_unit_mul
import Theorems.hex_db.hex_33.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_addVal_l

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
theorem _root_.solution {l : ℕ} [Fact l.Prime] (hl : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (hl0 : (l : O) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    IsDiscreteValuationRing.addVal O (n : O) =
      (((IsDiscreteValuationRing.addVal O (l : O)).toNat * padicValNat l n : ℕ) : ℕ∞) := by
  obtain ⟨v, hv⟩ := natCast_unit_mul hl hn
  rw [hv, AddValuation.map_mul, AddValuation.map_pow, IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, IsDiscreteValuationRing.addVal O (l : O) = k := ⟨_, addVal_l hl0⟩
  rw [hk, ENat.toNat_coe, nsmul_eq_mul]
  push_cast
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
