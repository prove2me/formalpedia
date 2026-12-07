-- Prove2me | solution 1 for ModelDimension.ModelDim.ringKrullDim_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:57:46.823873+00:00
-- url     : https://prove2.me/submissions/87c17844-0bfa-47bd-902b-98becb68718d

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_ee.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimConeImageOfBirationalLinearSystem
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_32.hex_b0.Def_CompanionTheory_AutomorphicTheory_KrullDimension_TopologicalKrullDimModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompHt
open ModelDimension ModelDimension.ModelDim
namespace ModelDimension.ModelDim
theorem _root_.solution {A Ω : Type} [CommRing A] [Field Ω] [CharZero Ω] (φ : A →+* Ω)
    (hφ : Function.Injective φ) (hfr : ∀ x : Ω, ∃ a b : A, x = φ a / φ b) (hft : Algebra.FiniteType ℤ A) {d : ℕ}
    (hd : Algebra.trdeg ℤ Ω = d) : ringKrullDim A = (d + 1 : ℕ) := by
  have : IsDomain A := hφ.isDomain φ
  have : CharZero A := φ.charZero
  let _ : Algebra A Ω := φ.toAlgebra
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : IsFractionRing A Ω := IsFractionRing.of_field _ _ hfr
  have : Algebra.IsAlgebraic A Ω := IsLocalization.isAlgebraic Ω (nonZeroDivisors A)
  have h1 := GroundTheory.Heights₂.Heights.IntDomainDim.proof A (algebraMap ℤ A).injective_int
  rw [h1, ← GlobalTheory.trdeg_eq_of_isAlgebraic_top ℤ A Ω, hd, Cardinal.toENat_nat]
  norm_cast
end ModelDimension.ModelDim
