-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.aeval_ratio_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:45.228459+00:00
-- url     : https://prove2.me/submissions/564741f7-463a-4f8d-8d81-3f5247d32174

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_99.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_map_aeval_int
import Theorems.hex_0b.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} (y : (Σ k, J k) → Ω)
    (c : ∀ k, J k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (w : (Σ k, J k) → R) (u : K → R)
    (hu : ∀ k, w ⟨k, c k⟩ * u k = 1) (hw : ∀ g ∈ mCoordIdeal y, aeval w g = 0)
    (f : MvPolynomial (Σ k, J k) ℤ) (hf : aeval (fun p => y p / y ⟨p.1, c p.1⟩) f = 0) :
    aeval (fun p => w p * u p.1) f = 0 := by
  obtain ⟨F, d, hF⟩ := exists_homog c f
  have h1 := hF R w (fun p => w p * u p.1) (fun k => w ⟨k, c k⟩) hu (fun p => ?_)
  · have h2 := hF (MvPolynomial K Ω) (fun p => C (y p) * X p.1)
      (fun p => C (y p / y ⟨p.1, c p.1⟩)) (fun k => C (y ⟨k, c k⟩) * X k)
      (fun k => by simp [div_self (hy k)])
      (fun p => by
        rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ (hy p.1)])
    have h3 : F ∈ mCoordIdeal y := by
      change mConeMap y F = 0
      change aeval _ F = 0
      rw [h2]
      have := map_aeval_int (C : Ω →+* MvPolynomial K Ω) (fun p => y p / y ⟨p.1, c p.1⟩) f
      rw [← this, hf]
      simp
    have h4 := hw F h3
    rw [h1] at h4
    have hunit : IsUnit (∏ k, w ⟨k, c k⟩ ^ d) :=
      Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
        (fun k _ => (IsUnit.of_mul_eq_one _ (hu k)).pow d)
    exact (hunit.mul_right_eq_zero).1 h4
  · have := hu p.1
    rw [mul_assoc, mul_comm (u p.1), this, mul_one]
end GlobalTheory.CompanionTheory.Ar.TiePoints
