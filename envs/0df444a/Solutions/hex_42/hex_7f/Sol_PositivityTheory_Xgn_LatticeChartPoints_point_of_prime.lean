-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeChartPoints.point_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:09.54018+00:00
-- url     : https://prove2.me/submissions/28d1562e-9c75-408e-ae67-15c74d4492f3

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembership
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
import Theorems.hex_e7.hex_4c.Thm_PositivityTheory_Xgn_LatticeChartPoints_unitAt_mul_iff
import Theorems.hex_2e.hex_49.Thm_PositivityTheory_Xgn_LatticeChartPoints_exists_incl
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeChartPoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type}
namespace PositivityTheory.Xgn.LatticeChartPoints
theorem _root_.solution (C : Cpt ξ → Prop)
    (A : Type) [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime] (O : Type) [CommRing O]
    [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
    (B : Subalgebra ℤ Ω) (R : Subalgebra O Ω) (hle : ∀ a ∈ B, a ∈ R)
    (hpt : ∀ I : Ideal B, I.IsPrime → ∃ q, C q ∧ ∀ s : B, s ∉ I ↔ unitAt ξ q (s : Ω))
    (hreg : ∀ a ∈ B, ∀ q, C q → a ∈ regAt ξ q)
    (hconst : ∀ a : A, algebraMap A Ω a ∈ B)
    (hloc : ∀ t ∈ R, ∃ s : A, s ∉ m ∧ algebraMap A Ω s * t ∈ B)
    (P : Ideal R) (hP : P.IsPrime) :
    ∃ q : Cpt ξ, C q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) ∧
      ∀ s : R, s ∉ P ↔ unitAt ξ q (s : Ω) := by
  obtain ⟨φ, hφ⟩ := exists_incl B R hle
  obtain ⟨q, hq, hI⟩ := hpt (P.comap φ) (Ideal.comap_isPrime φ P)
  have hAO : ∀ a : A, algebraMap A Ω a = algebraMap O Ω (algebraMap A O a) := fun a =>
    IsScalarTower.algebraMap_apply A O Ω a
  have hnot : ∀ a : A, a ∉ m → φ ⟨_, hconst a⟩ ∉ P := by
    intro a ha hmem
    have hu : IsUnit (algebraMap A O a) := IsLocalization.map_units O (⟨a, ha⟩ : m.primeCompl)
    have he : φ ⟨_, hconst a⟩ = algebraMap O R (algebraMap A O a) :=
      Subtype.ext ((hφ _).trans (hAO a))
    rw [he] at hmem
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hu.map _))
  have hunit : ∀ a : A, a ∉ m → unitAt ξ q (algebraMap A Ω a) := fun a ha =>
    (hI ⟨_, hconst a⟩).1 (fun h => hnot a ha (Ideal.mem_comap.1 h))
  refine ⟨q, hq, fun o => ?_, fun s => ?_⟩
  · obtain ⟨a, ha, hb⟩ := hloc _ (R.algebraMap_mem o)
    obtain ⟨h0, -, h2⟩ := hunit a ha
    have : algebraMap O Ω o = (algebraMap A Ω a)⁻¹ * (algebraMap A Ω a * algebraMap O Ω o) := by
      rw [← _root_.mul_assoc, inv_mul_cancel₀ h0, _root_.one_mul]
    rw [this]
    exact mul_mem h2 (hreg _ hb q hq)
  · obtain ⟨a, ha, hb⟩ := hloc s s.2
    refine Iff.trans ?_ ((hI ⟨_, hb⟩).trans (unitAt_mul_iff (hunit a ha)))
    have he : φ ⟨_, hb⟩ = φ ⟨_, hconst a⟩ * s := Subtype.ext (by
      rw [hφ, MulMemClass.coe_mul, hφ])
    rw [Ideal.mem_comap, he, hP.mul_mem_iff_mem_or_mem]
    exact ⟨fun h h' => h'.elim (hnot a ha) h, fun h h' => h (Or.inr h')⟩
end PositivityTheory.Xgn.LatticeChartPoints
