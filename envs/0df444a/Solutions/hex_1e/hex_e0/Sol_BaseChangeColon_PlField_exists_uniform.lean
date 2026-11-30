-- Prove2me | solution 1 for BaseChangeColon.PlField.exists_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:23:34.518149+00:00
-- url     : https://prove2.me/submissions/91048c9d-0ac7-499b-b6d5-efdcfc9a5a30

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
import Theorems.hex_91.hex_06.Thm_BaseChangeColon_PlField_Good_mono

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
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V' : Ideal (MRing ι F'))
variable {V'}
namespace BaseChangeColon.PlField
theorem _root_.solution [∀ k, Fintype (ι k)] [FiniteDimensional F F']
    (h : ∀ c a, ∃ n, Good (F := F) V' n c a) : ∃ n, ∀ c a, Good (F := F) V' n c a := by
  classical
  choose nn hnn using h
  let b := Module.finBasis F F'
  let n := Finset.univ.sup fun p : (∀ k, ι k) × Fin (Module.finrank F F') => nn p.1 (b p.2)
  refine ⟨n, fun c a => ?_⟩
  have hb : ∀ i, Good (F := F) V' n c (b i) := fun i =>
    (hnn c (b i)).mono (Finset.le_sup (f := fun p : (∀ k, ι k) × Fin (Module.finrank F F') => nn p.1 (b p.2))
      (Finset.mem_univ (c, i)))
  choose G hG hV using hb
  refine ⟨∑ i, C (b.repr a i) * G i, ?_, ?_⟩
  · exact IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.C_mul (hG i) _
  · have h1 : ∑ i, C (algebraMap F F' (b.repr a i)) *
        (C (b i) * (∏ k, X ⟨k, c k⟩) ^ n - MvPolynomial.map (algebraMap F F') (G i)) ∈ V' :=
      Ideal.sum_mem _ fun i _ => V'.mul_mem_left _ (hV i)
    have h2 : (C a : MRing ι F') = ∑ i, C (algebraMap F F' (b.repr a i)) * C (b i) := by
      conv_lhs => rw [← b.sum_repr a]
      simp only [map_sum, Algebra.smul_def, map_mul]
    convert h1 using 1
    rw [h2]
    simp only [map_sum, map_mul, map_C, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
end BaseChangeColon.PlField
