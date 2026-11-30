-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.mem_OOv_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:15.915085+00:00
-- url     : https://prove2.me/submissions/6373489b-1276-4608-a4cb-717b614e843b

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_57.hex_be.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_OOv
import Theorems.hex_a6.hex_6b.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_isDVR_OOv
import Theorems.hex_b2.hex_8d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_alg_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution {a : K} (h : v.valuation K a ≤ 1) : a ∈ OOv (K := K) v := by
  have := isDVR_OOv (K := K) v
  rcases ValuationRing.isInteger_or_isInteger (OOv (K := K) v) a with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [← hc]
    exact c.2
  · by_cases ha : a = 0
    · rw [ha]; exact Subalgebra.zero_mem _
    obtain ⟨r, s, hs, hrs⟩ := (mem_OOv v _).mp c.2
    have hc' : a⁻¹ = algebraMap R K r * (algebraMap R K s)⁻¹ := by
      rw [← hrs, ← hc]
      rfl
    have hs0 := alg_ne_zero (K := K) v hs
    by_cases hr : r ∈ v.asIdeal
    · exfalso
      have h1 : v.valuation K (algebraMap R K r) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]; exact (v.intValuation_lt_one_iff_mem r).2 hr
      have h2 : v.valuation K (algebraMap R K s) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]; exact (v.intValuation_eq_one_iff_mem_primeCompl s).2 hs
      have h3 : v.valuation K a⁻¹ < 1 := by
        rw [hc', map_mul, map_inv₀, h2, inv_one, mul_one]; exact h1
      have h4 : v.valuation K (a * a⁻¹) < 1 := by
        rw [map_mul]
        calc v.valuation K a * v.valuation K a⁻¹ ≤ 1 * v.valuation K a⁻¹ := mul_le_mul' h le_rfl
          _ = v.valuation K a⁻¹ := one_mul _
          _ < 1 := h3
      rw [mul_inv_cancel₀ ha, map_one] at h4
      exact lt_irrefl _ h4
    · have hr0 := alg_ne_zero (K := K) v hr
      refine (mem_OOv v _).mpr ⟨s, r, hr, ?_⟩
      rw [← inv_inv a, hc']
      field_simp
end Formalism.MainNotions.Gaps.LocalGlobalPassage
