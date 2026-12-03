-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.isMultiHomogIdeal_pointIdeal_sup_map_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T02:25:45.381243+00:00
-- url     : https://prove2.me/submissions/703c5236-8857-4130-a558-08e663483d8d

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces
import Theorems.hex_cc.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Num_isMultiHomogIdeal_map_C
import Theorems.hex_a9.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Num_pointConeMap_component

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O]
    {Φ : Type} [Field Φ] [Algebra O Φ] (z : (Σ k, ι k) → Φ) (I : Ideal O) :
    IsMultiHomogIdeal (pointIdeal O z ⊔ I.map (C : O →+* MRing ι O)) := by
  intro f hf b
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  refine Submodule.add_mem_sup ?_ (isMultiHomogIdeal_map_C I v hv b)
  rw [pointIdeal, RingHom.mem_ker] at hu ⊢
  have h := pointConeMap_component (O := O) z b u
  rw [show (pointConeMap O z) u = 0 from hu, map_zero] at h
  exact h.symm
end GlobalTheory.CompanionTheory.Ar.Num
