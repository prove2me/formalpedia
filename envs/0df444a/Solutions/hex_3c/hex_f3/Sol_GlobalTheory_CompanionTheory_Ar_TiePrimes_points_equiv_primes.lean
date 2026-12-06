-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePrimes.points_equiv_primes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:33:57.892663+00:00
-- url     : https://prove2.me/submissions/deb34fb9-0207-439f-b753-8a6e16e1a969

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_16.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_Wp_isMultiProjPrime
import Theorems.hex_28.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_coord_le_Wp
import Theorems.hex_94.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_exists_point
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_inChart_iff
import Theorems.hex_58.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_inFibre_iff
import Theorems.hex_68.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_regAt_iff
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_specializes_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
theorem solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∃ e : Cpt ξ ≃ {W : Ideal (MRing J) // IsMultiProjPrime W ∧ mCoordIdeal y ≤ W}, (∀ p q : Cpt ξ, p.1 ⤳ q.1 ↔ (e p).1 ≤ (e q).1) ∧ (∀ (p : Cpt ξ) (c : (k : K) → J k), InChart ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) c p ↔ ∀ k, (MvPolynomial.X ⟨k, c k⟩ : MRing J) ∉ (e p).1) ∧ (∀ (p : Cpt ξ) (a : Ω), a ∈ regAt ξ p ↔ ∃ (d : K → ℕ) (g h : MRing J), IsMultiHomog g d ∧ IsMultiHomog h d ∧ h ∉ (e p).1 ∧ MvPolynomial.aeval y g = a * MvPolynomial.aeval y h) ∧ ∀ (p : Cpt ξ) (r : ℕ), InFibre ξ r p ↔ (r : MRing J) ∈ (e p).1 := by
  intro X Ω _ ξ K _ J _ y tie
  have hinj : Function.Injective (fun p : Cpt ξ =>
      (⟨Wp tie p, Wp_isMultiProjPrime tie p, coord_le_Wp tie p⟩ :
        {W : Ideal (MRing J) // IsMultiProjPrime W ∧ mCoordIdeal y ≤ W})) := by
    intro p q h
    have h' : Wp tie p = Wp tie q := congrArg Subtype.val h
    have h1 := (specializes_iff tie p q).2 h'.le
    have h2 := (specializes_iff tie q p).2 h'.ge
    exact Subtype.ext (h1.antisymm h2).eq
  have hsurj : Function.Surjective (fun p : Cpt ξ =>
      (⟨Wp tie p, Wp_isMultiProjPrime tie p, coord_le_Wp tie p⟩ :
        {W : Ideal (MRing J) // IsMultiProjPrime W ∧ mCoordIdeal y ≤ W})) := by
    rintro ⟨W, hW, hPW⟩
    obtain ⟨p, rfl⟩ := exists_point tie hW hPW
    exact ⟨p, rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, specializes_iff tie, fun p c => inChart_iff tie p c,
    regAt_iff tie, inFibre_iff tie⟩
