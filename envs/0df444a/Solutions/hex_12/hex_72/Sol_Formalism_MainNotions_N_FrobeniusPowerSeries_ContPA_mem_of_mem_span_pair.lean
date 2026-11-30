-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.mem_of_mem_span_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:29.48165+00:00
-- url     : https://prove2.me/submissions/435b4d41-2db1-45df-b090-cd79c7da1b92

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution {R : Type*} [CommRing R] {a b z : R} {J : Ideal R}
    (hz : z ∈ Ideal.span {a, b}) (ha : a ∈ J) (hb : b ∈ J) : z ∈ J := by
  exact (Ideal.span_le.mpr (by simp [Set.insert_subset_iff, ha, hb])) hz
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
