-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.Cont.prime_C_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:39:55.104802+00:00
-- url     : https://prove2.me/submissions/bdec9cf9-d871-4ff4-9a44-ad5d281d310b

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Theorems.hex_b5.hex_e1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_residue_unif
import Theorems.hex_03.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_C_unif_ne_zero
import Theorems.hex_43.hex_f9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_C_dvd_of_map_eq_zero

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
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Cont
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) : Prime (C ϖ : O⟦X⟧) := by
  refine ⟨Cont.C_unif_ne_zero hϖ, ?_, ?_⟩
  · intro hu
    have h1 := hu.map (PowerSeries.constantCoeff (R := O))
    rw [PowerSeries.constantCoeff_C] at h1
    exact hϖ.not_isUnit h1
  · intro f g hfg
    have hmap : (f * g).map (IsLocalRing.residue O) = 0 := by
      obtain ⟨h, hh⟩ := hfg
      rw [hh, map_mul, PowerSeries.map_C, Cont.residue_unif hϖ, map_zero, zero_mul]
    rw [map_mul] at hmap
    rcases mul_eq_zero.1 hmap with h | h
    · exact Or.inl (Cont.C_dvd_of_map_eq_zero hϖ f h)
    · exact Or.inr (Cont.C_dvd_of_map_eq_zero hϖ g h)
end Cont
end Formalism.MainNotions.N.FrobeniusPowerSeries
