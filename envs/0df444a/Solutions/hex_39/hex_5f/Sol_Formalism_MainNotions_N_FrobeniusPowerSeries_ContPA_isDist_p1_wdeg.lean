-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.isDist_p1_wdeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:01.147391+00:00
-- url     : https://prove2.me/submissions/8ee2b735-701b-4310-a86f-50448aee16ab

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_16.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_dist_of_map_eq
import Theorems.hex_79.hex_ca.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_residue_map_p1_eq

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
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hu : IsUnit u)
    (hp : p1 = C (l : O) * e + u * X ^ l) : IsDist p1 ∧ wdeg p1 = l := by
  exact dist_of_map_eq (hu.map (PowerSeries.map (IsLocalRing.residue O))) l (residue_map_p1_eq hl hp)
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
