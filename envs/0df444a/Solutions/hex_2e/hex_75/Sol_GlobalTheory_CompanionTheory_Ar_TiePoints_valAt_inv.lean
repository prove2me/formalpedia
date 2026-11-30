-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.valAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:16.100132+00:00
-- url     : https://prove2.me/submissions/0df144e2-8573-474e-9fee-b58ad42cf079

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom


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
theorem _root_.solution (hξ : IsCptGen ξ) {a : Ω} {r : R} (h : ValAt ξ z a r) (hr : IsUnit r) :
    a ≠ 0 ∧ ∃ r' : R, ValAt ξ z a⁻¹ r' ∧ r' * r = 1 := by
  obtain ⟨φ, h1, h2⟩ := ValHom.exists_valAt_hom X Ω ξ R z h.1 hξ
  obtain ⟨ha, e⟩ := (h1 a r).1 h
  obtain ⟨h0, _, hinv⟩ := (h2 ⟨a, ha⟩).1 (e ▸ hr)
  refine ⟨h0, φ ⟨a⁻¹, hinv⟩, (h1 _ _).2 ⟨hinv, rfl⟩, ?_⟩
  rw [← e, ← map_mul, ← map_one φ]
  congr 1
  exact Subtype.ext (inv_mul_cancel₀ h0)
end GlobalTheory.CompanionTheory.Ar.TiePoints
