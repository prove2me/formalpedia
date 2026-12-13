-- Prove2me | solution 1 for FiniteEnergyPlane.isExpC1Close_of_loopClose_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T22:30:47.841982+00:00
-- url     : https://prove2.me/submissions/ed3490b3-b6cd-4e8c-ac8c-3fb054f808d2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_81.hex_49.Thm_FiniteEnergyPlane_isExpC1Close_compactPart_of_loopClose_puncturedDisk
import Theorems.hex_95.hex_2c.Thm_FiniteEnergyPlane_isExpC1Close_ends_of_close_puncturedDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem isExpC1Close_of_loopClose_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η →
          (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
            ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
          IsExpC1Close H r α ε' Γ u Γ₀ u₀ := by
  obtain ⟨α, hα, r₁, hr₁, hB⟩ := isExpC1Close_ends_of_close_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  have hA := isExpC1Close_compactPart_of_loopClose_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  refine ⟨α, hα, r₁, hr₁, fun r hr hrr ε' hε' => ?_⟩
  obtain ⟨εA, hεA, hA'⟩ := hA r hr ε' hε'
  obtain ⟨εB, hεB, hB'⟩ := hB r hr hrr ε' hε'
  refine ⟨min (min εA εB) ε', lt_min (lt_min hεA hεB) hε', ?_⟩
  intro η hη hηε p hp Γ u hΓ hu hemb hpos hend hpp hclose hcpt hloop
  have hηA : η ≤ εA := hηε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηB : η ≤ εB := hηε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηε' : η ≤ ε' := hηε.trans (min_le_right _ _)
  obtain ⟨σ, hσ, hσend⟩ := hclose
  refine ⟨σ, fun z => (hσ z).trans_le hηε', ?_, ?_⟩
  · exact hA' η hη hηA p hp Γ u hΓ hu hemb hpos hend hpp ⟨σ, hσ, hσend⟩ hcpt hloop
  · exact hB' η hη hηB p hp Γ u hΓ hu hemb hpos hend hpp σ hσ hσend hcpt

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η →
          (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
            ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
          IsExpC1Close H r α ε' Γ u Γ₀ u₀ :=
  isExpC1Close_of_loopClose_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
