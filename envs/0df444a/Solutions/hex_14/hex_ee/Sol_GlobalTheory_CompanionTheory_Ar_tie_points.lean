-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.tie_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:57:24.632964+00:00
-- url     : https://prove2.me/submissions/4936849b-91ba-4b05-b70c-7cfa6cd047a8

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_78.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_coords
import Theorems.hex_b4.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_coords_kill
import Theorems.hex_dc.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_coords_iff
import Theorems.hex_51.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_existsUnique_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (R : Type) [CommRing R] [IsLocalRing R], (∀ w : (Σ k, J k) → R, (∀ k, ∃ c, IsUnit (w ⟨k, c⟩)) → (∀ g ∈ mCoordIdeal y, MvPolynomial.aeval w g = 0) → ∃! z : Spec (CommRingCat.of R) ⟶ X, genPt ξ ⤳ centre z ∧ CoordsAt ξ y z w) ∧ (∀ z : Spec (CommRingCat.of R) ⟶ X, genPt ξ ⤳ centre z → ∃ w, CoordsAt ξ y z w) ∧ ∀ (z : Spec (CommRingCat.of R) ⟶ X) w, genPt ξ ⤳ centre z → CoordsAt ξ y z w → (∀ g ∈ mCoordIdeal y, MvPolynomial.aeval w g = 0) ∧ ∀ w', CoordsAt ξ y z w' ↔ ∃ a : K → Rˣ, w' = fun p => (a p.1 : R) * w p := by
  intro X Ω _ ξ K _ J _ y T R _ _
  exact ⟨fun w hu hk => TiePoints.existsUnique_point T w hu hk, fun z h => TiePoints.exists_coords T h,
    fun z w h hz => ⟨TiePoints.coords_kill T.gen h hz, fun w' => TiePoints.coords_iff T.gen hz w'⟩⟩
end GlobalTheory.CompanionTheory.Ar
