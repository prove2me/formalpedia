-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.not_mem_formIdeal_of_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:27.056381+00:00
-- url     : https://prove2.me/submissions/30a1f5d8-ac54-49f5-a465-289e0926f0d8

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_ae.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_mem_formIdeal
import Theorems.hex_7d.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_mem_of_aeval_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
open GroundTheory.Heights₂.Heights.NumbersDVR (pointConeMap blockWeight IsRelevant IsVerticalDivisor)
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} {Ω : Type} [Field Ω]
  (y : (Σ k, J k) → Ω)
variable {O : Type} [CommRing O] [Algebra O Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution {c : (k : K) → J k} (hc : segreVec y c ≠ 0)
    {W : Ideal (MvPolynomial (Σ k, J k) O)} (hW : W.IsPrime) (hPW : pointIdeal O y ≤ W)
    (hxW : ∀ b : K → ℕ, (∏ k, X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O) ∉ W) {ϖ : O}
    (hϖW : (C ϖ : MvPolynomial (Σ k, J k) O) ∉ W) (s : chartRing O (segreVec y) c)
    (hs : (s : Ω) = algebraMap O Ω ϖ) : s ∉ formIdeal y c hc W := by
  intro hm
  obtain ⟨b, h, hh, hv, hm⟩ := (mem_formIdeal y).1 hm
  have h0 : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (C ϖ : MvPolynomial (Σ k, J k) O) 0 :=
    isWeightedHomogeneous_C _ ϖ
  have e2 := mh_mul' (zero_add b).symm h0 (isMultiHomog_coord (O := O) c b)
  have h1 : C ϖ * (∏ k, X ⟨k, c k⟩ ^ b k) ∈ W := by
    refine mem_of_aeval_eq y hPW hh e2 ?_ hm
    rw [hv, hs, map_mul, aeval_coord, aeval_C]
  rcases hW.mem_or_mem h1 with h2 | h2
  · exact hϖW h2
  · exact hxW b h2
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
