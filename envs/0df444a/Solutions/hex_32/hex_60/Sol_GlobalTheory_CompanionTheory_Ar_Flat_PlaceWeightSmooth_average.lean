-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:32.360773+00:00
-- url     : https://prove2.me/submissions/908cb11d-bb92-4207-9df6-1be2171f2e70

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_cj_contDiff
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_T_complex_point_conjugate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} {t : (F →+* ℂ) → ℝ} {u : ((Σ k, ι k) → ℂ) → ℝ}
    (hu : IsPlaceWeight y φ t u) (ht : ∀ σ, t (ComplexEmbedding.conjugate σ) = t σ) :
    IsPlaceWeight y φ t (fun z => (u z + u (cj z)) / 2) := by
  have hconj : ∀ (c : K → ℂ) (z : (Σ k, ι k) → ℂ),
      cj (fun p => c p.1 * z p) = fun p => (starRingEnd ℂ) (c p.1) * cj z p := by
    intro c z
    funext p
    simp [cj]
  refine ⟨fun c z hc => ?_, ?_, fun σ z hz => ?_⟩
  · rw [hu.inv c z hc, hconj, hu.inv _ _ fun k => (map_ne_zero _).mpr (hc k)]
  · have hmaps : Set.MapsTo (cj (K := K) (ι := ι)) {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
        {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
      intro z hz k
      obtain ⟨i, hi⟩ := hz k
      exact ⟨i, by simpa [cj] using hi⟩
    exact (hu.smooth.add (hu.smooth.comp cj_contDiff.contDiffOn hmaps)).div_const 2
  · have h1 := hu.near σ z hz
    have h3 := hu.near (ComplexEmbedding.conjugate σ) (cj z) (GlobalTheory.T.complex_point_conjugate K ι Ω F y φ σ z hz)
    rw [ht σ] at h3
    have h2 : ∀ᶠ z' in 𝓝 z, u (cj z') = t σ :=
      Filter.Tendsto.eventually ((cj_contDiff (K := K) (ι := ι) (n := 0)).continuous.continuousAt) h3
    filter_upwards [h1, h2] with z' e1 e2
    rw [e1, e2]
    ring
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
